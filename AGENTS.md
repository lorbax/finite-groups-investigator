# Research CLI conventions

Every command must work across research projects. Name commands for operations
such as `prove`, `check`, `search`, and `literature`.
Treat a manuscript named in a feature request as a project to configure and test.

Take research inputs from command arguments or the selected project's files.
Keep manuscript paths, theorem lists, LaTeX labels, Lean declarations, conjectures,
and example data in the research project. Adding a project or a theorem must
require only project files.

When changing a project-facing command, exercise the same binary on two different
project layouts, including a project outside the tool checkout.
