# Review record: emoji-free UTF-8 text rule

Pull request 381 (`text-emoji-free-utf8`), reviewed head 91a2ab48f, resolved head 1ff894117. Tier T3
(`review_tier.py --meaning`: the change alters what a rule requires). The workspace reader pair read it:
`agy` on gemini-4-neon-low (exit 0, tree unchanged) and opencode on nemotron-3.5-lightning-free, the free
row that answered after Muse, DeepSeek, hy4-flash, flint and mimo refused on their free limit or route. The
nemotron reader ran without its high-effort variant and with its shell denied, so it read files and ran no
command. The owner chose the pair alone over further readers. The Advisor reviewed last.

## Change

`AGENTS.md` ("Text") reads: checked-in text is emoji-free UTF-8 American English. Lean sources use the
Unicode notation of Mathlib, and Markdown, shell and Rocq text may use Greek letters, mathematical symbols,
arrows, box drawing and accented names. Bytes a tool decodes as ASCII stay ASCII, and the guide names the
three tools: `ci/quantum-sources/make_span_mutants.py` reads its Rocq source with `encoding="ascii"`, and
`ci/quantum-sources/cd_sign_rocq_ast.py` and `ci/kernel_replay_evidence.py` reject non-ASCII identifiers.

## Dispositions

1. agy: the welcomed list omitted arrows, box drawing and accented names. Fixed in 1ff894117.
2. nemotron: five more `ci/` tools read or write ASCII. Refuted for `compare_hilbert_cell_header.py` (a
   sha256-pinned external header and Rocq output), `compare_signed_xor_gram.sh`, `compare_shared_cartan.py`
   and `flocq_manifest.py` (writes of generated output). Boundary for `render_inventory.py`, which reads
   gororoba-open's `confine_theorems_N.v` inventories, each pinned by sha256, so their bytes cannot change.
3. nemotron: commit messages not read (shell denied). Not run by that reader; agy read both and confirmed them.

## Verification

Hosted checks on 1ff894117: `build`, `quick`, `main-gate` and `rocq-changed` pass. The change touches
`AGENTS.md` alone, so no proof or build input changes.
