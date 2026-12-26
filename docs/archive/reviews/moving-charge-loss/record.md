# Review record: loss of a moving charged body

Target: `lean/GororobaMath/Relativity/MovingChargeLoss.lean`. Each reader was asked whether every statement says what its
docstring says, and whether any statement is trivial, vacuous or weaker than the text that cites it.

GLM 5.3 (high) and Mistral 5 Flash (max) read the module without a Lean toolchain and derived each identity by hand.

| Finding | Verdict | Action |
|---|---|---|
| `normal_field_flux` is the antisymmetry of the cross product; the physics is in the docstring | survives | the module docstring says that Maxwell's equations are not formalized |
| The magnetic field of `flux_eq_energy_add_stress` is assumed, not derived | survives | its docstring names the field |
| `loss` is linear in the signed speed | survives | the module docstring says what `v` stands for in a swing |
| The two `shellRatio` lemmas are facts about a definition | survives | the module docstring says so |
| `Relativity.MovingChargedSheet.flux_eq` is missing | refuted | it is a theorem of this library, outside the packet they read |

The Advisor read the module and asked for the note on the signed speed and for this record.

The hosted Codex round read commit 88a2a7e19.

| Finding | Verdict | Action |
|---|---|---|
| A `simp` that leaves goals for `ring` depends on the ambient simp set | survives | replaced by the `simp only` list that `simp?` prints |

The final module builds with `--wfail` on Lean 4.38.0-rc2, passes the kernel replay, and its 34 declarations rest on
`propext`, `Classical.choice` and `Quot.sound`. The build of the root file and the full Lean gate are not run.
