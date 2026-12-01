# Agent instructions for Tolean

- Human-facing text (README, docs/, code comments, commit messages, PR text, review comments and replies): load the `writing-style` skill (`.agents/skills/writing-style/SKILL.md`).
- No session links (`claude.ai/code/session…`, `Claude-Session:`) in commits or PR text.
- New decision record: `docs/decisions/YYYY-MM-DD-<slug>.md`, dated when decided; the docs build enforces the prefix.
- Lean proofs about the parser (do-blocks, loops, fuel, the round trip): load the `proof` skill (`.agents/skills/proof/SKILL.md`).
- After you open or push a PR, or when asked to monitor PRs or check comments: load the `code-contributor` skill (`.agents/skills/code-contributor/SKILL.md`).

## Review gate

The required `review-gate` status on a pull request's head commit passes when
two things hold. First, a PR comment headed `## Independent review summary`
has a `Head:` line with the first seven characters of the current head SHA.
Second, the PR has no unresolved review threads. Findings are inline review
threads, and each reviewer keeps one summary comment and edits it in place,
as `.agents/skills/independent-code-reviewer/SKILL.md` describes. Any push
changes the head, so the summary needs a new review round.
