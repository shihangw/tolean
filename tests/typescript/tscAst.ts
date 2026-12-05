/**
 * The reference for the Lean TypeScript parser: `tsc`'s syntax tree, printed
 * in the S-expression form of `tolean/TypeScript/Syntax/Print.lean`.
 *
 * It maps only the node kinds that the Lean parser reads, and refuses the
 * rest, with the same rules the Lean parser applies after parsing (such as
 * "no `return` outside a function"). So for every file:
 *
 * - if both accept it, the two trees must be equal, spans included;
 * - if this refuses it, the Lean parser must refuse it too.
 *
 * Columns count Unicode code points, as in the Lean parser.
 */
import ts from 'typescript';

export type Sexp = {
  head: string;
  span?: string;
  atoms: Array<string>;
  children: Array<Sexp>;
};

export type TscResult =
  | { kind: 'tree'; sexp: string }
  | { kind: 'refused'; reason: string };

class Refused extends Error {}

/** A `<` or `<<` operator anywhere in `node`, which the Lean parser refuses in a case test. */
function hasLessThan(node: ts.Node): boolean {
  if (
    ts.isBinaryExpression(node) &&
    (node.operatorToken.kind === ts.SyntaxKind.LessThanToken ||
      node.operatorToken.kind === ts.SyntaxKind.LessThanLessThanToken)
  ) {
    return true;
  }
  return ts.forEachChild(node, hasLessThan) ?? false;
}

/** The same rendering as `Sexp.render` in `tolean/Sexp.lean`. */
export function render(s: Sexp, indent = 0): string {
  const first = [s.head, ...(s.span === undefined ? [] : [s.span]), ...s.atoms].join(' ');
  const rest = s.children
    .map((child) => `\n${' '.repeat(indent + 2)}${render(child, indent + 2)}`)
    .join('');
  return `(${first}${rest})`;
}

const REFUSED_NAMES = new Set([
  'implements',
  'interface',
  'let',
  'package',
  'private',
  'protected',
  'public',
  'static',
  'yield',
  'await',
  'eval',
  'arguments',
]);

const TYPE_OPERATOR_WORDS = new Set(['keyof', 'unique', 'readonly', 'infer', 'asserts', 'is']);

const KEYWORD_TYPES = new Map<ts.SyntaxKind, string>([
  [ts.SyntaxKind.AnyKeyword, 'any'],
  [ts.SyntaxKind.UnknownKeyword, 'unknown'],
  [ts.SyntaxKind.NumberKeyword, 'number'],
  [ts.SyntaxKind.BigIntKeyword, 'bigint'],
  [ts.SyntaxKind.BooleanKeyword, 'boolean'],
  [ts.SyntaxKind.StringKeyword, 'string'],
  [ts.SyntaxKind.SymbolKeyword, 'symbol'],
  [ts.SyntaxKind.ObjectKeyword, 'object'],
  [ts.SyntaxKind.NeverKeyword, 'never'],
  [ts.SyntaxKind.UndefinedKeyword, 'undefined'],
  [ts.SyntaxKind.VoidKeyword, 'void'],
]);

/** The names that the type parser reads as keyword types. */
const KEYWORD_TYPE_NAMES = new Set([...KEYWORD_TYPES.values()]);

const BINARY_OPS = new Map<ts.SyntaxKind, string>([
  [ts.SyntaxKind.QuestionQuestionToken, '??'],
  [ts.SyntaxKind.BarBarToken, '||'],
  [ts.SyntaxKind.AmpersandAmpersandToken, '&&'],
  [ts.SyntaxKind.BarToken, '|'],
  [ts.SyntaxKind.CaretToken, '^'],
  [ts.SyntaxKind.AmpersandToken, '&'],
  [ts.SyntaxKind.EqualsEqualsToken, '=='],
  [ts.SyntaxKind.ExclamationEqualsToken, '!='],
  [ts.SyntaxKind.EqualsEqualsEqualsToken, '==='],
  [ts.SyntaxKind.ExclamationEqualsEqualsToken, '!=='],
  [ts.SyntaxKind.LessThanToken, '<'],
  [ts.SyntaxKind.GreaterThanToken, '>'],
  [ts.SyntaxKind.LessThanEqualsToken, '<='],
  [ts.SyntaxKind.GreaterThanEqualsToken, '>='],
  [ts.SyntaxKind.InstanceOfKeyword, 'instanceof'],
  [ts.SyntaxKind.InKeyword, 'in'],
  [ts.SyntaxKind.LessThanLessThanToken, '<<'],
  [ts.SyntaxKind.GreaterThanGreaterThanToken, '>>'],
  [ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken, '>>>'],
  [ts.SyntaxKind.PlusToken, '+'],
  [ts.SyntaxKind.MinusToken, '-'],
  [ts.SyntaxKind.AsteriskToken, '*'],
  [ts.SyntaxKind.SlashToken, '/'],
  [ts.SyntaxKind.PercentToken, '%'],
  [ts.SyntaxKind.AsteriskAsteriskToken, '**'],
]);

const ASSIGN_OPS = new Map<ts.SyntaxKind, string>([
  [ts.SyntaxKind.EqualsToken, '='],
  [ts.SyntaxKind.PlusEqualsToken, '+='],
  [ts.SyntaxKind.MinusEqualsToken, '-='],
  [ts.SyntaxKind.AsteriskEqualsToken, '*='],
  [ts.SyntaxKind.SlashEqualsToken, '/='],
  [ts.SyntaxKind.PercentEqualsToken, '%='],
  [ts.SyntaxKind.AsteriskAsteriskEqualsToken, '**='],
  [ts.SyntaxKind.LessThanLessThanEqualsToken, '<<='],
  [ts.SyntaxKind.GreaterThanGreaterThanEqualsToken, '>>='],
  [ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken, '>>>='],
  [ts.SyntaxKind.AmpersandEqualsToken, '&='],
  [ts.SyntaxKind.BarEqualsToken, '|='],
  [ts.SyntaxKind.CaretEqualsToken, '^='],
  [ts.SyntaxKind.AmpersandAmpersandEqualsToken, '&&='],
  [ts.SyntaxKind.BarBarEqualsToken, '||='],
  [ts.SyntaxKind.QuestionQuestionEqualsToken, '??='],
]);

const PREFIX_OPS = new Map<ts.SyntaxKind, string>([
  [ts.SyntaxKind.ExclamationToken, '!'],
  [ts.SyntaxKind.MinusToken, '-'],
  [ts.SyntaxKind.PlusToken, '+'],
  [ts.SyntaxKind.TildeToken, '~'],
]);

const UPDATE_OPS = new Map<ts.SyntaxKind, string>([
  [ts.SyntaxKind.PlusPlusToken, '++'],
  [ts.SyntaxKind.MinusMinusToken, '--'],
]);

function refuse(node: ts.Node, reason: string): never {
  throw new Refused(`${ts.SyntaxKind[node.kind]}: ${reason}`);
}

function lookup<K, V>(map: Map<K, V>, key: K, node: ts.Node): V {
  const value = map.get(key);
  if (value === undefined) {
    refuse(node, `unsupported ${ts.SyntaxKind[key as ts.SyntaxKind]}`);
  }
  return value;
}

class Printer {
  private readonly sf: ts.SourceFile;
  private readonly text: string;
  private inFunction = false;
  private loopDepth = 0;

  constructor(sf: ts.SourceFile) {
    this.sf = sf;
    this.text = sf.text;
  }

  private pos(offset: number): string {
    const { line } = this.sf.getLineAndCharacterOfPosition(offset);
    const lineStart = this.sf.getLineStarts()[line] ?? 0;
    const col = [...this.text.slice(lineStart, offset)].length + 1;
    return `${line + 1}:${col}`;
  }

  private span(node: ts.Node): string {
    return `${this.pos(node.getStart(this.sf))}-${this.pos(node.getEnd())}`;
  }

  private node(
    head: string,
    node: ts.Node,
    atoms: Array<string>,
    children: Array<Sexp>,
  ): Sexp {
    return { head, span: this.span(node), atoms, children };
  }

  private raw(node: ts.Node): string {
    return node.getText(this.sf);
  }

  private name(node: ts.Node): string {
    if (!ts.isIdentifier(node)) {
      refuse(node, 'expected a name');
    }
    const name = node.text;
    if (REFUSED_NAMES.has(name)) {
      refuse(node, `'${name}' is not supported as a name`);
    }
    return name;
  }

  /** Allow only the modifiers in `allowed`. */
  private modifiers(node: ts.Node, allowed: Array<ts.SyntaxKind>): Set<ts.SyntaxKind> {
    const found = new Set<ts.SyntaxKind>();
    for (const m of ts.canHaveModifiers(node) ? (ts.getModifiers(node) ?? []) : []) {
      if (!allowed.includes(m.kind)) {
        refuse(m, 'unsupported modifier');
      }
      found.add(m.kind);
    }
    if (ts.canHaveDecorators(node) && (ts.getDecorators(node)?.length ?? 0) > 0) {
      refuse(node, 'decorators');
    }
    return found;
  }

  module(): Sexp {
    return {
      head: 'module',
      atoms: [],
      children: this.sf.statements.map((s) => this.topLevel(s)),
    };
  }

  private topLevel(s: ts.Statement): Sexp {
    if (ts.isExportDeclaration(s)) {
      return this.exportDecl(s);
    }
    if (ts.isImportDeclaration(s)) {
      return this.importDecl(s);
    }
    if (ts.isFunctionDeclaration(s)) {
      return this.functionDecl(s, true);
    }
    if (ts.isInterfaceDeclaration(s)) {
      const exported = this.modifiers(s, [ts.SyntaxKind.ExportKeyword]).size > 0;
      const typeParams = this.typeParams(s);
      if (s.heritageClauses !== undefined) {
        refuse(s, 'extends');
      }
      return this.node(
        'interface',
        s,
        [this.name(s.name), ...(exported ? ['export'] : [])],
        [...typeParams, ...s.members.map((m) => this.field(m))],
      );
    }
    if (ts.isTypeAliasDeclaration(s)) {
      const exported = this.modifiers(s, [ts.SyntaxKind.ExportKeyword]).size > 0;
      const typeParams = this.typeParams(s);
      return this.node(
        'type',
        s,
        [this.name(s.name), ...(exported ? ['export'] : [])],
        [...typeParams, this.type(s.type)],
      );
    }
    if (ts.isClassDeclaration(s)) {
      return s.heritageClauses === undefined ? this.ordinaryClass(s) : this.errorClass(s);
    }
    if (ts.isEnumDeclaration(s)) {
      const exported = this.modifiers(s, [ts.SyntaxKind.ExportKeyword]).size > 0;
      return this.node(
        'enum',
        s,
        [this.name(s.name), ...(exported ? ['export'] : [])],
        s.members.map((m) => this.enumMember(m)),
      );
    }
    if (ts.isVariableStatement(s)) {
      const exported = this.modifiers(s, [ts.SyntaxKind.ExportKeyword]).size > 0;
      return this.variable(s, exported);
    }
    return this.statement(s);
  }

  /** `class Name extends Error { constructor(params) { super(message); } }`:
   * an error class, with at most a constructor whose body is one `super`
   * call. Ordinary classes have their own parser below. */
  private errorClass(s: ts.ClassDeclaration): Sexp {
    const exported = this.modifiers(s, [ts.SyntaxKind.ExportKeyword]).size > 0;
    if (s.name === undefined || s.typeParameters !== undefined) {
      refuse(s, 'class without a name, or with type parameters');
    }
    const clauses = s.heritageClauses ?? [];
    const base = clauses.length === 1 && clauses[0].token === ts.SyntaxKind.ExtendsKeyword &&
      clauses[0].types.length === 1 ? clauses[0].types[0] : undefined;
    if (base === undefined || base.typeArguments !== undefined || !ts.isIdentifier(base.expression) ||
        base.expression.text !== 'Error') {
      refuse(s, 'class that does not extend Error');
    }
    if (s.members.length === 0) {
      return this.node('class', s, [this.name(s.name), ...(exported ? ['export'] : [])], []);
    }
    const ctor = s.members[s.members.length - 1];
    if (!ts.isConstructorDeclaration(ctor) || ctor.body === undefined) {
      refuse(s, 'error fields must precede one constructor');
    }
    this.modifiers(ctor, []);
    const fields = new Set<string>();
    for (const member of s.members.slice(0, -1)) {
      if (!ts.isPropertyDeclaration(member) || !ts.isIdentifier(member.name) ||
          member.questionToken !== undefined || member.exclamationToken !== undefined ||
          member.initializer !== undefined ||
          !this.modifiers(member, [ts.SyntaxKind.ReadonlyKeyword]).has(ts.SyntaxKind.ReadonlyKeyword)) {
        refuse(member, 'required readonly error field');
      }
      const name = member.name.text;
      const matching = ctor.parameters.filter((p) => ts.isIdentifier(p.name) && p.name.text === name);
      const p = matching[0];
      const primitive = [ts.SyntaxKind.NumberKeyword, ts.SyntaxKind.BigIntKeyword,
        ts.SyntaxKind.BooleanKeyword, ts.SyntaxKind.StringKeyword];
      if (fields.has(name) || matching.length !== 1 || p.questionToken !== undefined ||
          p.modifiers?.some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword) ||
          member.type === undefined || !primitive.includes(member.type.kind) ||
          member.type.kind !== p.type?.kind) {
        refuse(member, 'error field needs one required same-name parameter with the same primitive type');
      }
      fields.add(name);
    }
    const properties = ctor.parameters.filter((p) =>
      p.modifiers?.some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword));
    const runtimeOrder = [...properties.map((p) => this.name(p.name)), ...fields];
    const normalizedOrder = ctor.parameters.filter((p) =>
      p.modifiers?.some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword) ||
      ts.isIdentifier(p.name) && fields.has(p.name.text)).map((p) => this.name(p.name));
    if (JSON.stringify(runtimeOrder) !== JSON.stringify(normalizedOrder)) {
      refuse(ctor, 'error field order must match parameter properties followed by separate declarations');
    }
    const params = ctor.parameters.map((p) => {
      const param = this.ctorParam(p, ts.isIdentifier(p.name) && fields.has(p.name.text));
      const field = s.members.find((m) => ts.isPropertyDeclaration(m) &&
        ts.isIdentifier(m.name) && m.name.text === this.name(p.name));
      if (field !== undefined && ts.isPropertyDeclaration(field) && field.type !== undefined) {
        param.span = `${this.pos(field.getStart(this.sf))}-${this.pos(field.type.getEnd())}`;
      }
      return param;
    });
    const body = ctor.body.statements;
    const call = body.length > 0 && ts.isExpressionStatement(body[0]) ? body[0].expression : undefined;
    if (call === undefined || !ts.isCallExpression(call) || call.expression.kind !== ts.SyntaxKind.SuperKeyword ||
        call.typeArguments !== undefined || call.arguments.length !== 1 || ts.isSpreadElement(call.arguments[0])) {
      refuse(ctor, "constructor body other than 'super(message);'");
    }
    let runtimeName: string | undefined;
    for (const statement of body.slice(1)) {
      const e = ts.isExpressionStatement(statement) ? statement.expression : undefined;
      if (e !== undefined && ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
          ts.isPropertyAccessExpression(e.left) && e.left.expression.kind === ts.SyntaxKind.ThisKeyword &&
          e.left.name.text === 'name') {
        if (runtimeName !== undefined || !ts.isStringLiteral(e.right)) {
          refuse(statement, 'this.name requires one string-literal assignment');
        }
        runtimeName = e.right.text;
        continue;
      }
      if (e === undefined || !ts.isBinaryExpression(e) || e.operatorToken.kind !== ts.SyntaxKind.EqualsToken ||
          !ts.isPropertyAccessExpression(e.left) || e.left.expression.kind !== ts.SyntaxKind.ThisKeyword ||
          !ts.isIdentifier(e.right) || e.left.name.text !== e.right.text ||
          fields.values().next().value !== e.right.text || !fields.delete(e.right.text)) {
        refuse(statement, 'unconditional assignment from a same-name parameter to an unassigned error field');
      }
    }
    if (fields.size > 0) refuse(ctor, 'each error field must be assigned');
    return this.node('class', s, [this.name(s.name), ...(exported ? ['export'] : [])], [
      ...params,
      this.expr(call.arguments[0]),
      ...(runtimeName === undefined ? [] :
        [{ head: 'error-name', atoms: [JSON.stringify(runtimeName)], children: [] }]),
    ]);
  }

  private ordinaryClass(s: ts.ClassDeclaration): Sexp {
    const exported = this.modifiers(s, [ts.SyntaxKind.ExportKeyword]).size > 0;
    if (s.name === undefined || s.typeParameters !== undefined) refuse(s, 'generic or anonymous class');
    if (s.members.filter(ts.isConstructorDeclaration).length > 1) refuse(s, 'multiple constructors');
    const members = s.members.map(m => {
      if (ts.isPropertyDeclaration(m)) {
        const mods = this.modifiers(m, [ts.SyntaxKind.ReadonlyKeyword]);
        if (!mods.has(ts.SyntaxKind.ReadonlyKeyword) || m.questionToken !== undefined ||
            m.initializer !== undefined || m.type === undefined || !ts.isIdentifier(m.name)) {
          refuse(m, 'ordinary classes require typed readonly fields');
        }
        return this.node('field', m, [m.name.text, 'readonly'], [this.type(m.type)]);
      }
      if (!ts.isConstructorDeclaration(m) && !ts.isMethodDeclaration(m)) refuse(m, 'unsupported class member');
      this.modifiers(m, []);
      if (m.body === undefined) refuse(m, 'class member without a body');
      const outer = { inFunction: this.inFunction, loopDepth: this.loopDepth };
      this.inFunction = true;
      this.loopDepth = 0;
      const body = this.statement(m.body);
      this.inFunction = outer.inFunction;
      this.loopDepth = outer.loopDepth;
      if (ts.isConstructorDeclaration(m)) {
        return { head: 'constructor', atoms: [], children: [...m.parameters.map(p => this.ctorParam(p)), body] };
      }
      if (m.typeParameters !== undefined || m.asteriskToken !== undefined ||
          m.questionToken !== undefined || !ts.isIdentifier(m.name)) refuse(m, 'unsupported class method');
      return this.node('method', m, [m.name.text], [
        ...m.parameters.map(p => this.param(p, true)),
        ...(m.type === undefined ? [] : [this.type(m.type)]), body,
      ]);
    });
    return this.node('class', s, [this.name(s.name), ...(exported ? ['export'] : [])], members);
  }

  /** A parameter of a constructor, which `readonly` may mark. */
  private ctorParam(p: ts.ParameterDeclaration, field = false): Sexp {
    const readonly = this.modifiers(p, [ts.SyntaxKind.ReadonlyKeyword]).size > 0 || field;
    if (p.dotDotDotToken !== undefined) {
      refuse(p, 'rest parameter');
    }
    if (p.initializer !== undefined) {
      refuse(p, 'default value');
    }
    return this.node(
      'param',
      p,
      [this.name(p.name), ...(p.questionToken !== undefined ? ['optional'] : []), ...(readonly ? ['readonly'] : [])],
      p.type === undefined ? [] : [this.type(p.type)],
    );
  }

  // `Name = "value"`. A name that is a reserved word is an identifier here.
  private enumMember(m: ts.EnumMember): Sexp {
    if (!ts.isIdentifier(m.name)) {
      refuse(m.name, 'enum member name');
    }
    if (m.initializer === undefined || !ts.isStringLiteral(m.initializer)) {
      refuse(m, 'enum member without a string value');
    }
    return this.node('member', m, [m.name.text, JSON.stringify(m.initializer.text)], []);
  }

  // `import { a, type B } from "./x.ts"` and `import type { B } from "./x.ts"`.
  private importDecl(s: ts.ImportDeclaration): Sexp {
    const clause = s.importClause;
    if (clause === undefined || clause.name !== undefined || s.attributes !== undefined) {
      refuse(s, 'import form');
    }
    const bindings = clause.namedBindings;
    if (bindings === undefined || !ts.isNamedImports(bindings)) {
      refuse(s, 'import form');
    }
    if (clause.phaseModifier === ts.SyntaxKind.DeferKeyword) {
      refuse(s, 'import defer');
    }
    const clauseType = clause.phaseModifier === ts.SyntaxKind.TypeKeyword;
    const names = bindings.elements.map((el) => this.importName(el, clauseType || el.isTypeOnly));
    const source = (s.moduleSpecifier as ts.StringLiteral).text;
    return this.node('import', s, [JSON.stringify(source)], names);
  }

  // A name of an import or an export list: `a`, `type B` or `a as b`. The
  // span is the name before `as`, as Tolean keeps it.
  private importName(el: ts.ImportSpecifier | ts.ExportSpecifier, typeOnly: boolean): Sexp {
    const original = el.propertyName ?? el.name;
    const alias = el.propertyName === undefined ? [] : ['as', this.name(el.name)];
    return this.node('name', original, [this.name(original), ...(typeOnly ? ['type'] : []), ...alias], []);
  }

  // `export { a, type B }`, `export type { B }`, `export { a } from "./x.ts"`
  // and `export { a as b }`.
  private exportDecl(s: ts.ExportDeclaration): Sexp {
    const clause = s.exportClause;
    if (clause === undefined || !ts.isNamedExports(clause) || s.attributes !== undefined ||
        (s.modifiers !== undefined && s.modifiers.length > 0)) {
      refuse(s, 'export form');
    }
    if (clause.elements.length === 0) {
      refuse(s, 'empty export list');
    }
    const names = clause.elements.map((el) => this.importName(el, s.isTypeOnly || el.isTypeOnly));
    const atoms = s.moduleSpecifier === undefined ? [] : [JSON.stringify((s.moduleSpecifier as ts.StringLiteral).text)];
    return this.node('export', s, atoms, names);
  }

  // Type parameters have no constraint, no default and no modifier. Tolean
  // keeps no span for them.
  private typeParams(
    s: ts.FunctionDeclaration | ts.InterfaceDeclaration | ts.TypeAliasDeclaration,
  ): Array<Sexp> {
    if (s.typeParameters?.hasTrailingComma) {
      refuse(s, "',' after the last type parameter");
    }
    return (s.typeParameters ?? []).map((tp) => {
      if (tp.constraint !== undefined) {
        refuse(tp, 'type parameter with a constraint');
      }
      if (tp.default !== undefined) {
        refuse(tp, 'type parameter with a default');
      }
      if ((tp.modifiers ?? []).length > 0) {
        refuse(tp, 'type parameter with a modifier');
      }
      return { head: 'type-param', atoms: [this.name(tp.name)], children: [] };
    });
  }

  /** A function declaration: at the top of the module, where it may have
   * `export`, or in a block of another function. Its body is a function of
   * its own, so no loop is around it. */
  private functionDecl(s: ts.FunctionDeclaration, topLevel: boolean): Sexp {
    const exported = this.modifiers(s, topLevel ? [ts.SyntaxKind.ExportKeyword] : []).size > 0;
    if (s.asteriskToken !== undefined) {
      refuse(s, 'generator');
    }
    const typeParams = this.typeParams(s);
    if (s.name === undefined || s.body === undefined) {
      refuse(s, 'function without a name or a body');
    }
    const params = s.parameters.map((p) => this.param(p, true));
    const returnType = s.type === undefined ? [] : [this.type(s.type)];
    const outer = { inFunction: this.inFunction, loopDepth: this.loopDepth };
    this.inFunction = true;
    this.loopDepth = 0;
    const body = this.statement(s.body);
    this.inFunction = outer.inFunction;
    this.loopDepth = outer.loopDepth;
    return this.node(
      'function',
      s,
      [this.name(s.name), ...(exported ? ['export'] : [])],
      [...typeParams, ...params, ...returnType, body],
    );
  }

  /** A parameter. A function may have an optional one, `x?: T`, but the Lean
   * parser refuses one in an arrow function, where `(a?: T) => a` starts like
   * the conditional `(a ? …`. */
  private param(p: ts.ParameterDeclaration, optionalOK: boolean): Sexp {
    this.modifiers(p, []);
    if (p.dotDotDotToken !== undefined) {
      refuse(p, 'rest parameter');
    }
    if (p.questionToken !== undefined && !optionalOK) {
      refuse(p, 'optional parameter of an arrow function');
    }
    if (p.initializer !== undefined) {
      refuse(p, 'default value');
    }
    return this.node(
      'param',
      p,
      [this.name(p.name), ...(p.questionToken !== undefined ? ['optional'] : [])],
      p.type === undefined ? [] : [this.type(p.type)],
    );
  }

  private field(m: ts.TypeElement): Sexp {
    if (!ts.isPropertySignature(m)) {
      refuse(m, 'not a property signature');
    }
    const readonly = this.modifiers(m, [ts.SyntaxKind.ReadonlyKeyword]).size > 0;
    if (!ts.isIdentifier(m.name)) {
      refuse(m.name, 'field name');
    }
    if (m.type === undefined) {
      refuse(m, 'field without a type');
    }
    if ((m as { initializer?: ts.Expression }).initializer !== undefined) {
      refuse(m, 'field initializer');
    }
    return this.node(
      'field',
      m,
      [
        m.name.text,
        ...(readonly ? ['readonly'] : []),
        ...(m.questionToken === undefined ? [] : ['optional']),
      ],
      [this.type(m.type)],
    );
  }

  /** `const g = (x: T): R => { … }` in the body of a function: a local
   * function, which the Lean tree holds as a function declaration, because
   * both bind `g` where they stand. Anything else, such as a name before
   * `=>` without parentheses, is left to `variable`, which refuses an arrow
   * function with a body in braces. */
  private localArrow(s: ts.VariableStatement): Sexp | undefined {
    const list = s.declarationList;
    const [decl, ...more] = list.declarations;
    if (!this.inFunction || this.declarationKind(list) !== 'const' || decl === undefined || more.length > 0) {
      return undefined;
    }
    const e = decl.initializer;
    if (
      !ts.isIdentifier(decl.name) ||
      decl.type !== undefined ||
      decl.exclamationToken !== undefined ||
      e === undefined ||
      !ts.isArrowFunction(e) ||
      !ts.isBlock(e.body) ||
      e.modifiers !== undefined ||
      e.typeParameters !== undefined ||
      this.text[e.getStart(this.sf)] !== '('
    ) {
      return undefined;
    }
    // ECMA-262 allows no line break before `=>`, and the Lean parser reads
    // the statement as a declaration then, which it refuses. Only the trivia
    // right before `=>` counts, as for the Lean token's `newlineBefore`.
    const arrow = e.equalsGreaterThanToken;
    if (this.text.slice(arrow.getFullStart(), arrow.getStart(this.sf)).includes('\n')) {
      return undefined;
    }
    const params = e.parameters.map((p) => this.param(p, false));
    const returnType = e.type === undefined ? [] : [this.type(e.type)];
    const outer = { inFunction: this.inFunction, loopDepth: this.loopDepth };
    this.loopDepth = 0;
    const body = this.statement(e.body);
    this.inFunction = outer.inFunction;
    this.loopDepth = outer.loopDepth;
    return this.node('function', s, [this.name(decl.name)], [...params, ...returnType, body]);
  }

  private variable(s: ts.VariableStatement, exported: boolean): Sexp {
    const list = s.declarationList;
    const kind = this.declarationKind(list);
    const [decl, ...more] = list.declarations;
    if (decl === undefined || more.length > 0) {
      refuse(s, 'not exactly one declarator');
    }
    if (decl.exclamationToken !== undefined) {
      refuse(decl, 'definite assignment');
    }
    if (kind === 'const' && decl.initializer === undefined) {
      refuse(decl, 'const without a value');
    }
    if (ts.isArrayBindingPattern(decl.name)) {
      if (exported) {
        refuse(decl.name, 'exported destructuring');
      }
      if (decl.initializer === undefined) {
        refuse(decl, 'destructuring without a value');
      }
      return this.node(kind, s, [], [
        this.arrayPattern(decl.name),
        ...(decl.type === undefined ? [] : [this.type(decl.type)]),
        this.expr(decl.initializer),
      ]);
    }
    if (ts.isObjectBindingPattern(decl.name)) {
      if (exported) refuse(decl.name, 'exported destructuring');
      if (decl.initializer === undefined) refuse(decl, 'destructuring without a value');
      const pattern = decl.name;
      if (pattern.elements.length === 0) refuse(pattern, 'empty object pattern');
      const properties = pattern.elements.map(el => {
        if (el.dotDotDotToken !== undefined) refuse(el, 'object rest binding');
        if (el.initializer !== undefined) refuse(el, 'default value');
        const name = this.name(el.name);
        if (el.propertyName === undefined) {
          return this.node('shorthand', el, [name], []);
        }
        if (!ts.isIdentifier(el.propertyName)) refuse(el.propertyName, 'object binding key');
        return this.node('property', el, [el.propertyName.text], [
          this.node('ident', el.name, [name], []),
        ]);
      });
      return this.node(kind, s, [], [
        this.node('object-pattern', pattern, [], [
          this.node('object', pattern, [], properties),
        ]),
        ...(decl.type === undefined ? [] : [this.type(decl.type)]),
        this.expr(decl.initializer),
      ]);
    }
    return this.node(
      kind,
      s,
      [this.name(decl.name), ...(exported ? ['export'] : [])],
      [
        ...(decl.type === undefined ? [] : [this.type(decl.type)]),
        ...(decl.initializer === undefined ? [] : [this.expr(decl.initializer)]),
      ],
    );
  }

  /** `[a, , ...r]`: a name, a hole (an omitted expression) or the rest
   * element for each place. The Lean parser refuses a pattern that is empty
   * or ends with a hole or a `,`, so that its last place is a name or the
   * rest element. */
  private arrayPattern(p: ts.ArrayBindingPattern): Sexp {
    const elems = p.elements;
    const last = elems[elems.length - 1];
    if (last === undefined) {
      refuse(p, 'empty array pattern');
    }
    if (elems.hasTrailingComma || ts.isOmittedExpression(last)) {
      refuse(p, "',' before the ']' of an array pattern");
    }
    const places = elems.map((el, i): Sexp => {
      if (ts.isOmittedExpression(el)) {
        return { head: 'hole', atoms: [], children: [] };
      }
      if (el.initializer !== undefined) {
        refuse(el, 'default value');
      }
      if (el.dotDotDotToken !== undefined) {
        if (i !== elems.length - 1) {
          refuse(el, 'element after the rest element');
        }
        return { head: 'rest', atoms: [this.name(el.name)], children: [] };
      }
      return { head: 'name', atoms: [this.name(el.name)], children: [] };
    });
    return { head: 'array-pattern', atoms: [], children: places };
  }

  /** The declaration at the start of a counted `for`. */
  private forDeclaration(list: ts.VariableDeclarationList): Sexp {
    const kind = this.declarationKind(list);
    const [decl, ...more] = list.declarations;
    if (decl === undefined || more.length > 0) {
      refuse(list, 'not exactly one declarator');
    }
    if (decl.exclamationToken !== undefined) {
      refuse(decl, 'definite assignment');
    }
    if (kind === 'const' && decl.initializer === undefined) {
      refuse(decl, 'const without a value');
    }
    return {
      head: kind,
      atoms: [this.name(decl.name)],
      children: [
        ...(decl.type === undefined ? [] : [this.type(decl.type)]),
        ...(decl.initializer === undefined ? [] : [this.expr(decl.initializer)]),
      ],
    };
  }

  private declarationKind(list: ts.VariableDeclarationList): 'const' | 'let' {
    const flags = list.flags & ts.NodeFlags.BlockScoped;
    if (flags === ts.NodeFlags.Const) {
      return 'const';
    }
    if (flags === ts.NodeFlags.Let) {
      return 'let';
    }
    refuse(list, 'not const or let');
  }

  /** The body of `if`, `else`, `for` or `while`. */
  private branch(s: ts.Statement): Sexp {
    if (ts.isVariableStatement(s) || ts.isFunctionDeclaration(s)) {
      refuse(s, 'declaration without a block');
    }
    return this.statement(s);
  }

  private loopBody(s: ts.Statement): Sexp {
    this.loopDepth += 1;
    const body = this.branch(s);
    this.loopDepth -= 1;
    return body;
  }

  /** A statement of a `switch` clause: a `break` at its top ends the
   * `switch`, so it may stand outside a loop. */
  private clauseItem(s: ts.Statement): Sexp {
    if (ts.isBreakStatement(s)) {
      if (s.label !== undefined) {
        refuse(s, 'label');
      }
      return this.node('break', s, [], []);
    }
    return this.statement(s);
  }

  private statement(s: ts.Statement): Sexp {
    if (ts.isVariableStatement(s)) {
      this.modifiers(s, []);
      const local = this.localArrow(s);
      if (local !== undefined) {
        return local;
      }
      return this.variable(s, false);
    }
    if (ts.isExpressionStatement(s)) {
      return this.node('expr', s, [], [this.expr(s.expression)]);
    }
    if (ts.isReturnStatement(s)) {
      if (!this.inFunction) {
        refuse(s, 'return outside a function');
      }
      return this.node('return', s, [], s.expression === undefined ? [] : [this.expr(s.expression)]);
    }
    if (ts.isThrowStatement(s)) {
      // `tsc` reads `throw` and a line break as a `throw` of a missing name,
      // and leaves the error to the checker.
      if (ts.isIdentifier(s.expression) && s.expression.text === '') {
        refuse(s, 'line break after throw');
      }
      return this.node('throw', s, [], [this.expr(s.expression)]);
    }
    if (ts.isTryStatement(s)) {
      if (s.finallyBlock !== undefined || s.catchClause === undefined) {
        refuse(s, 'finally is not supported');
      }
      const binding = s.catchClause.variableDeclaration;
      if (binding === undefined || !ts.isIdentifier(binding.name) || binding.type !== undefined) {
        refuse(s, 'catch requires an unannotated identifier');
      }
      return this.node('try', s, [binding.name.text], [
        this.statement(s.tryBlock), this.statement(s.catchClause.block),
      ]);
    }
    if (ts.isIfStatement(s)) {
      const children = [this.expr(s.expression), this.branch(s.thenStatement)];
      if (s.elseStatement !== undefined) {
        children.push(this.branch(s.elseStatement));
      }
      return this.node('if', s, [], children);
    }
    if (ts.isForOfStatement(s)) {
      if (s.awaitModifier !== undefined) {
        refuse(s, 'for await');
      }
      const init = s.initializer;
      if (!ts.isVariableDeclarationList(init)) {
        refuse(init, 'for-of without a declaration');
      }
      const kind = this.declarationKind(init);
      const [decl, ...more] = init.declarations;
      if (decl === undefined || more.length > 0 || decl.type !== undefined) {
        refuse(init, 'for-of declaration');
      }
      if (ts.isArrayBindingPattern(decl.name)) {
        const pattern = this.arrayPattern(decl.name);
        return this.node('for-of', s, [kind], [pattern, this.expr(s.expression), this.loopBody(s.statement)]);
      }
      return this.node(
        'for-of',
        s,
        [kind, this.name(decl.name)],
        [this.expr(s.expression), this.loopBody(s.statement)],
      );
    }
    if (ts.isForStatement(s)) {
      // The three parts keep no span in the Lean tree, so their nodes have none.
      const init: Array<Sexp> = [];
      if (s.initializer !== undefined) {
        if (!ts.isVariableDeclarationList(s.initializer)) {
          refuse(s.initializer, 'for without a declaration');
        }
        init.push(this.forDeclaration(s.initializer));
      }
      return this.node('for', s, [], [
        { head: 'init', atoms: [], children: init },
        { head: 'test', atoms: [], children: s.condition === undefined ? [] : [this.expr(s.condition)] },
        { head: 'update', atoms: [], children: s.incrementor === undefined ? [] : [this.expr(s.incrementor)] },
        this.loopBody(s.statement),
      ]);
    }
    if (ts.isWhileStatement(s)) {
      return this.node('while', s, [], [this.expr(s.expression), this.loopBody(s.statement)]);
    }
    if (ts.isBlock(s)) {
      return this.node('block', s, [], s.statements.map((st) => this.statement(st)));
    }
    if (ts.isBreakStatement(s) || ts.isContinueStatement(s)) {
      if (s.label !== undefined) {
        refuse(s, 'label');
      }
      if (this.loopDepth === 0) {
        refuse(s, 'outside a loop');
      }
      return this.node(ts.isBreakStatement(s) ? 'break' : 'continue', s, [], []);
    }
    if (ts.isEmptyStatement(s)) {
      return this.node('empty', s, [], []);
    }
    if (ts.isFunctionDeclaration(s)) {
      if (!this.inFunction) {
        refuse(s, 'function declaration in a block outside a function');
      }
      return this.functionDecl(s, false);
    }
    if (ts.isSwitchStatement(s)) {
      const clauses = s.caseBlock.clauses;
      if (clauses.filter((c) => ts.isDefaultClause(c)).length > 1) {
        refuse(s, 'more than one default');
      }
      // The Lean tree keeps no span for a clause.
      const children = clauses.map((c): Sexp => {
        const test: Array<Sexp> = [];
        if (ts.isCaseClause(c)) {
          if (hasLessThan(c.expression)) {
            refuse(c, "'<' or '<<' in a case test");
          }
          test.push(this.expr(c.expression));
        }
        return {
          head: ts.isCaseClause(c) ? 'case' : 'default',
          atoms: [],
          children: [...test, ...c.statements.map((st) => this.clauseItem(st))],
        };
      });
      return this.node('switch', s, [], [this.expr(s.expression), ...children]);
    }
    refuse(s, 'unsupported statement');
  }

  /** An element of an array literal, or an argument: `...e` or `e`. */
  private element(e: ts.Expression): Sexp {
    if (ts.isSpreadElement(e)) {
      return this.node('spread', e, [], [this.expr(e.expression)]);
    }
    return this.expr(e);
  }

  private expr(e: ts.Expression): Sexp {
    if (ts.isIdentifier(e)) {
      return this.node('ident', e, [this.name(e)], []);
    }
    if (ts.isNumericLiteral(e)) {
      return this.node('number', e, [this.raw(e)], []);
    }
    if (ts.isBigIntLiteral(e)) {
      return this.node('bigint', e, [this.raw(e)], []);
    }
    if (ts.isStringLiteral(e)) {
      return this.node('string', e, [JSON.stringify(e.text)], []);
    }
    if (ts.isRegularExpressionLiteral(e)) {
      const raw = e.text;
      const end = raw.lastIndexOf('/');
      const flags = raw.slice(end + 1);
      if (!raw.startsWith('/(?:') || !/^[gimsuy]*$/.test(flags)
          || new Set(flags).size !== flags.length) {
        refuse(e, 'regex literals must start with a non-capturing group and use supported flags');
      }
      return this.node('regexp', e,
        [JSON.stringify(raw.slice(1, end)), ...(flags === '' ? [] : [JSON.stringify(flags)])], []);
    }
    switch (e.kind) {
      case ts.SyntaxKind.TrueKeyword:
        return this.node('true', e, [], []);
      case ts.SyntaxKind.FalseKeyword:
        return this.node('false', e, [], []);
      case ts.SyntaxKind.NullKeyword:
        return this.node('null', e, [], []);
      case ts.SyntaxKind.ThisKeyword:
        return this.node('this', e, [], []);
      default:
        break;
    }
    if (ts.isArrayLiteralExpression(e)) {
      return this.node(
        'array',
        e,
        [],
        e.elements.map((el) => {
          if (ts.isOmittedExpression(el)) {
            refuse(el, 'hole');
          }
          return this.element(el);
        }),
      );
    }
    if (ts.isObjectLiteralExpression(e)) {
      return this.node(
        'object',
        e,
        [],
        e.properties.map((p) => this.property(p)),
      );
    }
    if (ts.isParenthesizedExpression(e)) {
      return this.node('paren', e, [], [this.expr(e.expression)]);
    }
    if (ts.isPropertyAccessExpression(e)) {
      if (!ts.isIdentifier(e.name)) {
        refuse(e, 'private name');
      }
      const kind = e.questionDotToken !== undefined ? 'optMember' : 'member';
      return this.node(kind, e, [e.name.text], [this.expr(e.expression)]);
    }
    if (ts.isElementAccessExpression(e)) {
      return this.node(e.questionDotToken !== undefined ? 'optIndex' : 'index', e, [],
        [this.expr(e.expression), this.expr(e.argumentExpression)]);
    }
    if (ts.isCallExpression(e)) {
      if (e.questionDotToken !== undefined || e.typeArguments !== undefined) {
        refuse(e, 'optional call or type arguments');
      }
      return this.node('call', e, [], [
        this.expr(e.expression),
        ...e.arguments.map((a) => this.element(a)),
      ]);
    }
    if (ts.isNewExpression(e)) {
      // `new C<A>(args)`, where `C` is a name that the type parser reads as
      // the name of a type.
      if (!ts.isIdentifier(e.expression) || e.arguments === undefined) {
        refuse(e, "'new' of something other than a name, or without arguments");
      }
      const name = e.expression.text;
      if (TYPE_OPERATOR_WORDS.has(name) || KEYWORD_TYPE_NAMES.has(name)) {
        refuse(e, `'new ${name}'`);
      }
      return this.node('new', e, [this.name(e.expression)], [
        ...(e.typeArguments ?? []).map((t) => this.type(t)),
        ...e.arguments.map((a) => this.element(a)),
      ]);
    }
    if (ts.isPrefixUnaryExpression(e)) {
      const update = UPDATE_OPS.get(e.operator);
      if (update !== undefined) {
        this.target(e.operand);
        return this.node('prefix', e, [update], [this.expr(e.operand)]);
      }
      return this.node('unary', e, [lookup(PREFIX_OPS, e.operator, e)], [this.expr(e.operand)]);
    }
    if (ts.isPostfixUnaryExpression(e)) {
      this.target(e.operand);
      return this.node('postfix', e, [lookup(UPDATE_OPS, e.operator, e)], [this.expr(e.operand)]);
    }
    if (ts.isTypeOfExpression(e)) {
      return this.node('unary', e, ['typeof'], [this.expr(e.expression)]);
    }
    if (ts.isVoidExpression(e)) {
      return this.node('unary', e, ['void'], [this.expr(e.expression)]);
    }
    if (ts.isBinaryExpression(e)) {
      const kind = e.operatorToken.kind;
      const assign = ASSIGN_OPS.get(kind);
      if (assign !== undefined) {
        this.target(e.left);
        return this.node('assign', e, [assign], [this.expr(e.left), this.expr(e.right)]);
      }
      const op = lookup(BINARY_OPS, kind, e.operatorToken);
      this.checkMixing(e, op);
      if (op === '**' && this.isUnaryOperation(e.left)) {
        refuse(e, 'unary operand of **');
      }
      return this.node('binary', e, [op], [this.expr(e.left), this.expr(e.right)]);
    }
    if (ts.isAsExpression(e)) {
      const t = e.type;
      if (!ts.isTypeReferenceNode(t) || !ts.isIdentifier(t.typeName) || t.typeName.text !== 'const' ||
          t.typeArguments !== undefined) {
        refuse(e, 'type assertion other than as const');
      }
      return this.node('asConst', e, [], [this.expr(e.expression)]);
    }
    if (ts.isSatisfiesExpression(e)) {
      return this.node('satisfies', e, [], [this.expr(e.expression), this.type(e.type)]);
    }
    if (ts.isConditionalExpression(e)) {
      return this.node('cond', e, [], [
        this.expr(e.condition),
        this.expr(e.whenTrue),
        this.expr(e.whenFalse),
      ]);
    }
    if (ts.isArrowFunction(e)) {
      this.modifiers(e, []);
      if (e.typeParameters !== undefined) {
        refuse(e, 'generic arrow function');
      }
      if (e.type !== undefined) {
        refuse(e, 'return type of an arrow function');
      }
      const params = e.parameters.map((p) => this.param(p, false));
      if (ts.isBlock(e.body)) {
        // ECMA-262 §15.3: a body in braces is a function body, where
        // `return` may stand and no loop around the arrow is in reach.
        const outer = { inFunction: this.inFunction, loopDepth: this.loopDepth };
        this.inFunction = true;
        this.loopDepth = 0;
        const body = this.statement(e.body);
        this.inFunction = outer.inFunction;
        this.loopDepth = outer.loopDepth;
        return this.node('arrow-block', e, [], [...params, body]);
      }
      return this.node('arrow', e, [], [...params, this.expr(e.body)]);
    }
    refuse(e, 'unsupported expression');
  }

  /** A unary operation, which cannot be the base of `**`. An update such as
   * `--x` can. */
  private isUnaryOperation(e: ts.Expression): boolean {
    return (
      (ts.isPrefixUnaryExpression(e) && !UPDATE_OPS.has(e.operator)) ||
      ts.isTypeOfExpression(e) ||
      ts.isVoidExpression(e)
    );
  }

  /** `??` cannot be mixed with `&&` or `||` without parentheses. */
  private checkMixing(e: ts.BinaryExpression, op: string): void {
    const opOf = (x: ts.Expression): string | undefined =>
      ts.isBinaryExpression(x) ? BINARY_OPS.get(x.operatorToken.kind) : undefined;
    const sides = [opOf(e.left), opOf(e.right)];
    const logical = (o: string | undefined): boolean => o === '&&' || o === '||';
    if (op === '??' && sides.some(logical)) {
      refuse(e, '?? mixed with && or ||');
    }
    if (logical(op) && sides.includes('??')) {
      refuse(e, '?? mixed with && or ||');
    }
  }

  /** Only a name, a property or an element can be assigned. */
  private target(e: ts.Expression): void {
    let inner = e;
    while (ts.isParenthesizedExpression(inner)) {
      inner = inner.expression;
    }
    // tsc parses `a?.b = 1` and `a?.b++`, and only its checker reports them;
    // JS refuses them as early errors, and so does the Lean parser.
    const optional = ts.isPropertyAccessExpression(inner) && inner.questionDotToken !== undefined;
    if (
      optional ||
      (!ts.isIdentifier(inner) && !ts.isPropertyAccessExpression(inner) && !ts.isElementAccessExpression(inner))
    ) {
      refuse(e, 'assignment target');
    }
  }

  private property(p: ts.ObjectLiteralElementLike): Sexp {
    if (ts.isShorthandPropertyAssignment(p)) {
      if (p.objectAssignmentInitializer !== undefined) {
        refuse(p, 'shorthand initializer');
      }
      return this.node('shorthand', p, [this.name(p.name)], []);
    }
    if (ts.isSpreadAssignment(p)) {
      return this.node('spread', p, [], [this.expr(p.expression)]);
    }
    if (!ts.isPropertyAssignment(p)) {
      refuse(p, 'unsupported property');
    }
    const key = p.name;
    let atom: string;
    if (ts.isIdentifier(key)) {
      atom = key.text;
    } else if (ts.isStringLiteral(key)) {
      atom = JSON.stringify(key.text);
    } else if (ts.isNumericLiteral(key)) {
      atom = this.raw(key);
    } else {
      refuse(key, 'unsupported key');
    }
    return this.node('property', p, [atom], [this.expr(p.initializer)]);
  }

  private type(t: ts.TypeNode): Sexp {
    const keyword = KEYWORD_TYPES.get(t.kind);
    if (keyword !== undefined) {
      return this.node('type-keyword', t, [keyword], []);
    }
    if (ts.isLiteralTypeNode(t)) {
      const lit = t.literal;
      switch (lit.kind) {
        case ts.SyntaxKind.NullKeyword:
          return this.node('type-null', t, [], []);
        case ts.SyntaxKind.TrueKeyword:
          return this.node('type-literal', t, ['true'], []);
        case ts.SyntaxKind.FalseKeyword:
          return this.node('type-literal', t, ['false'], []);
        case ts.SyntaxKind.StringLiteral:
          return this.node('type-literal', t, [JSON.stringify((lit as ts.StringLiteral).text)], []);
        case ts.SyntaxKind.NumericLiteral:
        case ts.SyntaxKind.BigIntLiteral:
          return this.node('type-literal', t, [this.raw(lit)], []);
        default:
          refuse(t, 'unsupported literal type');
      }
    }
    if (ts.isTypeReferenceNode(t)) {
      if (!ts.isIdentifier(t.typeName)) {
        refuse(t, 'qualified name');
      }
      const name = t.typeName.text;
      if (TYPE_OPERATOR_WORDS.has(name)) {
        refuse(t, `'${name}' as a type name`);
      }
      return this.node(
        'type-ref',
        t,
        [this.name(t.typeName)],
        (t.typeArguments ?? []).map((a) => this.type(a)),
      );
    }
    if (ts.isTypePredicateNode(t)) {
      if (t.assertsModifier || !ts.isIdentifier(t.parameterName) || !t.type) {
        refuse(t, 'only a parameter predicate is supported');
      }
      return this.node('type-predicate', t, [this.name(t.parameterName)], [this.type(t.type)]);
    }
    if (ts.isArrayTypeNode(t)) {
      return this.node('type-array', t, [], [this.type(t.elementType)]);
    }
    if (ts.isIndexedAccessTypeNode(t)) {
      if (!ts.isLiteralTypeNode(t.indexType) || !ts.isStringLiteral(t.indexType.literal)) {
        refuse(t, 'an indexed access type requires one literal string key');
      }
      return this.node('type-indexed', t, [JSON.stringify(t.indexType.literal.text)], [this.type(t.objectType)]);
    }
    if (ts.isUnionTypeNode(t)) {
      return this.node('type-union', t, [], t.types.map((m) => this.type(m)));
    }
    if (ts.isParenthesizedTypeNode(t)) {
      return this.node('type-paren', t, [], [this.type(t.type)]);
    }
    if (ts.isTupleTypeNode(t)) {
      return this.node('type-tuple', t, [], this.tupleElements(t));
    }
    if (ts.isTypeLiteralNode(t)) {
      return this.node('type-object', t, [], t.members.map((m) => this.typeField(m)));
    }
    if (ts.isFunctionTypeNode(t)) {
      if (t.typeParameters !== undefined) {
        refuse(t, 'a generic function type');
      }
      if (t.parameters.hasTrailingComma) {
        refuse(t, 'a trailing comma after function type parameters');
      }
      const params = t.parameters.map((p) => {
        if (p.modifiers !== undefined || p.dotDotDotToken !== undefined || p.questionToken !== undefined) {
          refuse(p, 'a modifier, rest or optional parameter in a function type');
        }
        if (p.initializer !== undefined || p.type === undefined) {
          refuse(p, 'a function type parameter needs a type and no default');
        }
        return { head: 'type-fn-param', atoms: [this.name(p.name)], children: [this.type(p.type)] };
      });
      // After `=>`, a result type that starts with `{` or `|` reads like a
      // block body to the type-argument scan, so the Lean parser asks for
      // parentheses there.
      const head = t.type.getFirstToken(this.sf)?.kind;
      if (head === ts.SyntaxKind.OpenBraceToken || head === ts.SyntaxKind.BarToken) {
        refuse(t.type, 'function type result starts with { or |');
      }
      return this.node('type-function', t, [], [...params, this.type(t.type)]);
    }
    // `readonly [A, B]`. `readonly` takes the whole array type after it, so
    // only a tuple may follow.
    if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword && ts.isTupleTypeNode(t.type)) {
      return this.node('type-tuple', t, ['readonly'], this.tupleElements(t.type));
    }
    refuse(t, 'unsupported type');
  }

  // The elements of a tuple type: at least one, each a plain type, and no `,`
  // after the last.
  private tupleElements(t: ts.TupleTypeNode): Array<Sexp> {
    if (t.elements.length === 0 || t.elements.hasTrailingComma) {
      refuse(t, 'empty tuple or trailing comma');
    }
    return t.elements.map((e) => {
      if (ts.isNamedTupleMember(e) || ts.isOptionalTypeNode(e) || ts.isRestTypeNode(e)) {
        refuse(e, 'named, optional or rest tuple element');
      }
      return this.type(e);
    });
  }

  private typeField(m: ts.TypeElement): Sexp {
    if (!ts.isPropertySignature(m)) {
      refuse(m, 'not a property signature');
    }
    const readonly = this.modifiers(m, [ts.SyntaxKind.ReadonlyKeyword]).size > 0;
    if (!ts.isIdentifier(m.name)) {
      refuse(m.name, 'field name');
    }
    if (m.type === undefined) {
      refuse(m, 'field without a type');
    }
    if ((m as { initializer?: ts.Expression }).initializer !== undefined) {
      refuse(m, 'field initializer');
    }
    return this.node(
      'type-field',
      m,
      [
        m.name.text,
        ...(readonly ? ['readonly'] : []),
        ...(m.questionToken === undefined ? [] : ['optional']),
      ],
      [this.type(m.type)],
    );
  }
}

/** Parse `text` with `tsc` and print its tree, or say why it is refused. */
export function tscAst(
  fileName: string,
  text: string,
  target = ts.ScriptTarget.Latest,
  eraseSpans = false,
): TscResult {
  const sf = ts.createSourceFile(fileName, text, target, true, ts.ScriptKind.TS);
  const diagnostics = (sf as unknown as { parseDiagnostics: Array<ts.Diagnostic> })
    .parseDiagnostics;
  const first = diagnostics[0];
  if (first !== undefined) {
    return {
      kind: 'refused',
      reason: `tsc: ${ts.flattenDiagnosticMessageText(first.messageText, '\n')}`,
    };
  }
  try {
    const tree = new Printer(sf).module();
    function erase(node: Sexp): Sexp {
      return {
        ...node,
        span: node.span === undefined ? undefined : '0:0-0:0',
        children: node.children.map(erase),
      };
    }
    return { kind: 'tree', sexp: render(eraseSpans ? erase(tree) : tree) };
  } catch (error) {
    if (error instanceof Refused) {
      return { kind: 'refused', reason: error.message };
    }
    throw error;
  }
}
