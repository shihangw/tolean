# Agent instructions for Tolean

- NEVER diverge from the official language specification. Before you change or review an interpreter (`*/Spec/*.lean`), a translator or what the output means: load the `spec-conformance` skill (`.agents/skills/spec-conformance/SKILL.md`).
- Human-facing text (README, docs/, code comments, commit messages, PR text, review comments and replies): load the `writing-style` skill (`.agents/skills/writing-style/SKILL.md`).
- No session links (`claude.ai/code/session…`, `Claude-Session:`) in commits or PR text.
- New decision record: `docs/decisions/YYYY-MM-DD-<slug>.md`, dated when decided; the docs build enforces the prefix.
- Development-only skills are in the private repository `shihangw/tolean-internal`. Without access, skip them. With access, clone it next to this checkout and load:
  - `../tolean-internal/.agents/skills/proof/SKILL.md` for Lean proofs about the parser (do-blocks, loops, fuel, the round trip).
  - `../tolean-internal/.agents/skills/code-contributor/SKILL.md` after you open or push a PR, or when asked to monitor PRs or check comments.

## Review gate

The `review-gate` status is a review-policy nudge, not a security control.
It passes on a pull request's head commit when some comment on the PR (a PR
comment, a review body or an inline review comment) mentions that head SHA.
The first seven characters are enough. It fails otherwise. Post or update the
independent review summary from
`.agents/skills/independent-code-reviewer/SKILL.md`, whose `Head:` line names
the reviewed commit. Any push changes the head, so it needs a new review.
The gate re-checks on each push and each PR comment, but not on review
events, so a review alone counts only from the next push or PR comment.
Anyone who can comment can satisfy it, and anyone with write access can
post the status, so it reminds; it does not enforce.

## Linked pull requests

A pull request is linked to another one when its description has a line such as
`Linked: shihangw/tolean#123` that names the other. When a pull request merges
into main here, `linked.yml` starts a workflow in `shihangw/tolean-internal`
that merges the open pull requests there that link to it. If one cannot merge,
that workflow fails: merge it by hand.

- The other direction does not work yet: a merge in `tolean-internal` merges nothing here.
- Another repository can merge its own linked pull requests by calling `merge-linked.yml`.

## Private test set

The required `private-corpus` status shows that a pull request's head passed
the cases in the private repository `shihangw/tolean-internal`. Each push to a
branch of this repository starts a run, and the pull request cannot merge until
it passes. Like `check` and `wasm`, the status stops a merge that nobody
checked, not an author who wants to get past it: a pull request can change the
code that runs the cases, and a workflow in it can report under the same name.
Never copy a private case, its name or its output into a public pull
request, comment or commit.

- When a change alters the output of a private case, push the new output to a branch of `tolean-internal` with the same name as the pull request's branch, before you push here. Open a pull request for that branch and link it to the one here (above).
- Start a run again: `gh workflow run check.yml -R shihangw/tolean-internal -f pull=<number> -f head=<full SHA>`.
- A private run starts only after the `build` job of ci passes. If that job failed and you re-run it, re-run the workflow `private-corpus` too, or start the run with the command above.
- A pull request from a fork starts no run, because its code could read the cases. A maintainer reads the code first and then starts the run with that command.
