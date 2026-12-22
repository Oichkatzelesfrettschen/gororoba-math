# Usage: awk -f ci/rocq-declared-axioms.awk SOURCE.v
# Prints one line "NESTED.MODULE.PATH.NAME" (the name alone at file level) for each top-level declaration
# of an assumption in a Rocq source: Axiom, Axioms, Parameter, Parameters,
# Conjecture, Conjectures at any depth outside a Module Type, and Hypothesis,
# Hypotheses, Variable, Variables, Context outside a Section as well; an attribute block
# (#[local], #[global], #[export,local]) and Local or Global before the keyword
# are skipped. It prints "!TOKEN" for each switch-off of a kernel check: the
# attribute bypass_check in any form (one line per line that names it) and the
# commands Unset Guard Checking, Unset Positivity Checking and Unset Universe
# Checking, with their Local, Global and attribute forms; Set forms and other
# options are out of scope. Comments (nested) are removed first.
# Limits, a textual reading: an attribute block that continues over several lines
# is read only from its first line (bypass_check is found on any line); a declaration that continues over several lines
# contributes its first line's names, or its keyword when that line names
# none; a declaration that follows another sentence on its line is not seen; a Module that opens with a body after
# ":=" on a later line, and a keyword inside a string literal, are misread. The
# kernel check (rocq check -o) stays the authority on a tree's assumptions.
function push(kind, name) { depth++; kinds[depth] = kind; names[depth] = name }
function pop() { if (depth > 0) depth-- }
function in_module_type(i) { for (i = 1; i <= depth; i++) if (kinds[i] == "T") return 1; return 0 }
function in_section(i) { for (i = 1; i <= depth; i++) if (kinds[i] == "S") return 1; return 0 }
function module_path(i, path) { path = ""; for (i = 1; i <= depth; i++) if (kinds[i] == "M") path = path (path == "" ? "" : ".") names[i]; return path }
function first_word(text) { sub(/[^A-Za-z].*/, "", text); return text }
function emit(rest, keyword, i, count, tokens, token, named) {
  sub(/:.*/, "", rest)
  gsub(/[()]/, " ", rest)
  count = split(rest, tokens, /[ \t]+/)
  for (i = 1; i <= count; i++) {
    token = tokens[i]
    sub(/\.$/, "", token)
    if (token != "") { named = 1; print (module_path() == "" ? "" : module_path() ".") token }
  }
  if (!named) print (module_path() == "" ? "" : module_path() ".") keyword
}
{
  line = $0
  clean = ""
  length_of_line = length(line)
  for (position = 1; position <= length_of_line; position++) {
    pair = substr(line, position, 2)
    if (pair == "(*") { comment++; position++; continue }
    if (pair == "*)" && comment > 0) { comment--; position++; continue }
    if (comment == 0) clean = clean substr(line, position, 1)
  }
  line = clean
  if (index(line, "bypass_check") > 0) print "!bypass_check"
  while (line ~ /^[ \t]*#\[/) {
    if (!sub(/^[ \t]*#\[[^]]*\][ \t]*/, "", line)) break
  }
  sub(/^[ \t]*Local[ \t]+/, "", line)
  sub(/^[ \t]*Global[ \t]+/, "", line)
  sub(/^[ \t]+/, "", line)
  if (match(line, /^Unset[ \t]+(Guard|Positivity|Universe)[ \t]+Checking/)) {
    token = substr(line, RSTART, RLENGTH)
    gsub(/[ \t]+/, " ", token)
    print "!" token
    next
  }
  if (match(line, /^Section[ \t]+[A-Za-z0-9_']+[ \t]*\./)) { push("S", ""); next }
  if (match(line, /^Module[ \t]+Type[ \t]+[A-Za-z0-9_']+/) && line !~ /:=/) { push("T", ""); next }
  if (match(line, /^Module[ \t]+[A-Za-z0-9_']+/) && line !~ /:=/ && line ~ /\.[ \t]*$/) {
    name = line
    sub(/^Module[ \t]+/, "", name)
    sub(/[^A-Za-z0-9_'].*/, "", name)
    push("M", name)
    next
  }
  if (match(line, /^End[ \t]+[A-Za-z0-9_']+[ \t]*\./)) { pop(); next }
  if (in_module_type()) next
  if (match(line, /^(Axioms?|Parameters?|Conjectures?)([ \t]|$)/)) {
    rest = line
    sub(/^[A-Za-z]+[ \t]*/, "", rest)
    emit(rest, first_word(line))
    next
  }
  if (!in_section() && match(line, /^(Hypothes[ie]s|Variables?|Context)([ \t]|$)/)) {
    rest = line
    sub(/^[A-Za-z]+[ \t]*/, "", rest)
    emit(rest, first_word(line))
  }
}
