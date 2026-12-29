# The guide names the weekly K2 run

Tier T2. The owner chose, on 2026-12-29, that `AGENTS.md` gain one
sentence naming the weekly `k2-instances` run with the checker's own
reduction, and a table of checks that run after a merge with the K2 row
and its 7-day bound. An earlier record,
`docs/archive/reviews/k2-hosted-gate/record.md`, notes that the weekly
wording was not selected on 2026-11-28; this ruling supersedes that
state.

## First independent pass

Gemini Helium medium reads efc681db2 and reports no finding on five
claims: the two schedules of `.github/workflows/k2-instances.yml` and
the Sunday run as the one with the checker's own reduction; the table
row, with no earlier check that catches a certificate the bytecode
machine accepts and the pure kernel rejects (`quick` compiles no
proof, the nightly `rocq` workflow reads the order file of
`rocq/k2-instances` alone, the Wednesday run uses the bytecode machine);
the sentence about `iso-lift-columns`; the place and register of the
text; the lead sentence of the table.

## Second independent pass

Iceman contributor (free) reads the same head with that result, searches
for a path by which the class stands longer than 7 days with every
scheduled run green, and finds none. No finding on the five claims. It
notes that the twice-a-week fact also stands in
`rocq/k2-instances/README.md` and in the header of
`ci/check_k2_instances.sh`; the guide restates that one fact.

## Checks

- `sh ci/check_agents_chain_size.sh`: exit 0, 17205 bytes.
- `sh ci/check.sh --quick=lints`: exit 0.
- No proof changes; none compiled.
