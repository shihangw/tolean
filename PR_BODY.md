Draft, not ready. Changed auxiliary statements so far:
- RoundTripStmt: localArrowRest_arrow, localArrowRest_assign now conclude `e.isArrowBlock = true` (was `False`).
- RoundTripStmt: localArrowHeadTry_decl, localArrowHead_decl take `hne` (value is not a block arrow); to be removed once block arrows are well formed.
- RoundTripExpr: AllRead takes `blk` explicitly.
- ParseWF: forInit_inv / parseForDeclaration_inv take the block parser `blk`.
New lemma: ParseWF Stmt.blockWords_getLast.
