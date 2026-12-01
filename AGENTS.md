# Agent instructions for Tolean

- Human-facing text (README, docs/, code comments, commit messages, PR text, review comments and replies): load the `writing-style` skill (`.agents/skills/writing-style/SKILL.md`).
- No session links (`claude.ai/code/session…`, `Claude-Session:`) in commits or PR text.
- New decision record: `docs/decisions/YYYY-MM-DD-<slug>.md`, dated when decided; the docs build enforces the prefix.
- Lean proofs about the parser (do-blocks, loops, fuel, the round trip): load the `proof` skill (`.agents/skills/proof/SKILL.md`).
- After you open or push a PR, or when asked to monitor PRs or check comments: load the `code-contributor` skill (`.agents/skills/code-contributor/SKILL.md`).

## Review gate

The `review-gate` check passes only when a pull request has a review of its
current head commit with no blocking findings. Post the review on the head
commit, and put these lines in its body:

```
Reviewed-head: <full head commit SHA>
Verdict: no blocking findings
```

If the review finds problems, write `Verdict: blocking findings` instead.
The check reads the latest such review of the head and ignores dismissed
ones. Any push changes the head, so it needs a new review.
