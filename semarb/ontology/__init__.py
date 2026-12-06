"""The ontology, as lean/SemArb/Ontology.lean declares it.

docs/ONTOLOGY_SPEC.md specifies it and Lean is its source. `types` is generated from Lean's own
printout of its declarations. `world` holds what is stated and what has happened, each value
checked against that printout. `amounts`, `law` and `knowledge` are the functions Lean defines:
the value of an expression, what a world's terms provide and what may happen next, and what a
statement means. `instances` holds terms on record as rows, and the worlds on which Lean and
Python are held to one another.
"""
