# Brief: predictions and producer of an F_p point set of V(f_6) at A_6 (gororoba-math pull request 473)

Read first: the workspace/AGENTS.md, then the worktree/AGENTS.md. Work read-only: edit no tracked file and add no file to the worktree; never commit, push or stash; start no cloud resource and spawn no subagents. Read no credential, key, token or login file (~/.ssh, ~/.config, ~/.aws, ~/.netrc, any auth.json or .env) and nothing of the private documents repositories. Run the self-test with: /usr/bin/python3 -B local/a5-tower/research/w13-a6-index-group/z6_line_sections.py --self-test (about 3 seconds). Do not run --out with stage p0 or p1: the predictions are registered and their first run belongs to the owner of the row. Your own small checks may use at most 200 lines and one prime other than 65521 and 65537, one process, under 2 minutes, with scratch files under TMPDIR.

Material: the git worktree the worktree at commit 6761960eac8900e7566f30f463a7b5f34975b799. Read git diff origin/main...HEAD. Files: local/a5-tower/research/w13-a6-index-group/PREDICTIONS-z6.md, local/a5-tower/research/w13-a6-index-group/PREDICTIONS-z6.sha256, local/a5-tower/research/w13-a6-index-group/z6_line_sections.py.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. The minor D_j(z) equals (f_6(z) z_j)^2 with deg f_6 = 14; on a line a + t b, with j the least index with b_j != 0, D_j divided by (a_j + t b_j)^2 is a square, of degree 28 exactly when D_j(b) != 0. Falsifier: one line that breaks it.
2. The script tests P0a to P0f and P1a to P1f as written in the prediction file, with its thresholds. Falsifier: a threshold, count, block list or control that differs between the two files, or a stated falsifier that no code reads.
3. The validators recompute what they check and refuse each corrupted record for the stated reason. Falsifier: a corrupted record that validate_p0 or validate_p1 accepts, or a self-test case that passes for another reason.
4. P1f is sound: x -> pi x with signs s maps ker C_z to ker C_(z'), so images under the valid map lie on the same variety and keep rank_1, while a sum of two points breaks the Plucker quadrics and a wrong map leaves V(f_6). Falsifier: a sign or index convention that differs between transport() and transport_bivectors(), or a reason a wrong map could keep the rank although the block sees the variety.
5. The p1 record does not read the timing of the p0 record, and both records are byte-stable apart from "meta". Falsifier: any time, order or thread dependence elsewhere.
6. The text claims no result, and the revision note states truly what changed against da6c3b318. Falsifier: git diff da6c3b318..HEAD.

Report each finding with file and line, a severity, and the command and output behind it. Name also the weakest prediction and what is missing. Close with the last line VERDICT: proceed or VERDICT: fix first.
