# The formalisation of Quiver in Lean 4

This package is a Lean 4 formalisation of Quiver, the term-rewriting
language for adaptive automata.  It mechanises the semantics of the
language, as the reference implementation gives it, the results and the
traces of the examples, the theorem of type-safety, and the theorem of
Turing-completeness in full, both ways.

The reference implementation of the language is in
`https://github.com/cereda/quiver`, and its language reference is the document
that fixes the semantics.

The paper this package formalises is *Quiver: a term-rewriting language for
adaptive automata*, whose source is published at
`https://github.com/cereda/quiver-article`.

## Building

```
lake build Quiver
```

The build needs Lean 4.36.0 (`lean-toolchain`) and Mathlib `v4.36.0`
(`lakefile.toml`).  The build is warning-free (`lake build Quiver --wfail`
succeeds).

## The modules

| module | what it gives |
| --- | --- |
| `Quiver/Syntax.lean` | the syntax: expressions, values, environments, transitions, automata, clauses and rules |
| `Quiver/Budget.lean` | the budget of a run: the fuel of the evaluation, the fuel of the rewriting, and the number of transitions the run may follow |
| `Quiver/Equality.lean` | the structural equality of expressions and values |
| `Quiver/Automaton.lean` | the automaton, its lookups, and the insertion and removal of transitions |
| `Quiver/Match.lean` | the matching of a pattern against a value, and the types of patterns and values |
| `Quiver/Eval.lean` | the evaluation of expressions, and the fourteen primitives |
| `Quiver/EvalMono.lean` | the monotonicity of the evaluation: more fuel gives the same result |
| `Quiver/FirstOrder.lean` | the first-order fragment of the language: the evaluation of a term that mentions no function does not depend on the fuel, and the terms of the encoding of a counter machine are first-order and shallow |
| `Quiver/EvalFuel.lean` | the congruence of the run with respect to the evaluations: two budgets that evaluate the terms of the rules the same way give the same run |
| `Quiver/Divergence.lean` | the self-application, the term that applies it to itself, and the theorem that its evaluation fails at every fuel |
| `Quiver/EvalUnbounded.lean` | the evaluation of the terms without a fuel: the unbounded evaluation is the limit of the bounded ones, and the divergence gap is stated exactly |
| `Quiver/Render.lean` | the rendering of values, expressions and transitions, used by the traces |
| `Quiver/Rewrite.lean` | the firing of the rules of a strategy, with the trace of the firing |
| `Quiver/RewriteMono.lean` | the monotonicity of the rewriting: more fuel gives the same result |
| `Quiver/RewriteFinite.lean` | the rewriting without a fuel: the application of the clauses as a well-founded recursion, and the finiteness of the rewriting of a step |
| `Quiver/RewriteUnbounded.lean` | the rewriting without a fuel and without a fuel of the evaluation: the application of the clauses with a parameterised evaluator, and the exact divergence gap |
| `Quiver/Recognize.lean` | the deterministic step, closure and recognition, and their non-deterministic counterparts |
| `Quiver/RunMono.lean` | the monotonicity of the run: more transitions give the same result |
| `Quiver/RunCong.lean` | the congruence of the run with respect to the budget, and the monotonicity in the number of transitions |
| `Quiver/TraceCert.lean` | the trace of a run is a certificate of its outcome: the certificate is the list of the steps of the run, the checker replays the run, and the certified run and the run terminate together |
| `Quiver/TypeSafe.lean` | the theorem of type-safety |
| `Quiver/Programs.lean` | the hand-transcribed example programs |
| `Quiver/Examples.lean` | the results and the traces of the examples |
| `Quiver/Counter.lean` | the counter machines, and their uniform encoding in Quiver |
| `Quiver/CounterSim.lean` | the simulation of one step of a counter machine by the firing of a rule |
| `Quiver/Turing.lean` | the simulation of a whole computation, and the forward half of the theorem of Turing-completeness |
| `Quiver/TuringFaithful.lean` | the converse of the simulation: the outcome of the encoded program is the outcome of the machine |
| `Quiver/TuringExamples.lean` | a worked example: the machine that accepts the words of even length |
| `Quiver/Steps.lean` | the number of transitions the run of the encoded program needs: one per symbol of the word, one per instruction of the machine, and two more |
| `Quiver/RichCounter.lean` | the counter machines whose instructions have several cases, in the shape of the literal scheme |
| `Quiver/Literal.lean` | the literal scheme, and the program it produces |
| `Quiver/LiteralSim.lean` | the firing of the rules of the scheme, and the conditions the machine must satisfy |
| `Quiver/LiteralRun.lean` | the simulation of the scheme: the run of the program follows the computation of the machine |
| `Quiver/LiteralExamples.lean` | the check that the program of the example is exactly the program the scheme produces |
| `Quiver/Unbounded.lean` | the unbounded computation of a program, and the reduction of the halting problem to it |
| `Quiver/Sharpness.lean` | the thresholds of the termination are necessary: a program that terminates above them, and never terminates below them |
| `Quiver/BudgetIndependent.lean` | the answer of the run of the encoded program does not depend on the budget, and the bounded question is decidable |
| `Quiver/Diagonal.lean` | the diagonal argument: the code of a machine, the linking of two machines, and the undecidability of the diagonal problem |
| `Quiver/Repl.lean` | the commands of the interactive loop, and the completion of the line the user is typing |
| `Quiver/Loader.lean` | the loader of a program: the summary, the builder of the automaton, the selector of the strategy, the resolver of the includes, and the state of a session |
| `Quiver/LoaderExamples.lean` | the checks of the loader on concrete programs |
| `Quiver/Parser.lean` | the parser of the language: the lexer and the recursive-descent parser of the reference implementation |
| `Quiver/ParserExamples.lean` | the checks of the parser on the example programs |
| `Quiver/Fresh.lean` | the generator of fresh states, and the theorems about it |
| `Quiver/Guard.lean` | the cycle guard: the analysis of the rules, and the search of the cycle among the internal transitions |
| `Quiver/GuardSound.lean` | the soundness of the analysis, and the preservation of the internal transitions by the evaluation and by the elementary actions |
| `Quiver/GuardClauses.lean` | the preservation of the internal transitions by the clauses, by the rules and by the rewrite step |
| `Quiver/GuardCycle.lean` | the theorem that the program the guard refuses never accepts |
| `Quiver/GuardNondet.lean` | the same theorem for the non-deterministic mode |
| `Quiver/GuardExamples.lean` | the checks of the guard, of the analysis and of the search on concrete programs |
| `Quiver/Nondet.lean` | the agreement of the two modes of recognition: the non-deterministic recognition of a functional program is the deterministic one |
| `Quiver/NondetAdequate.lean` | the adequacy of the non-deterministic mode: the encoded program accepts the encoded word exactly when the machine accepts it |
| `Quiver/LiteralNondet.lean` | the agreement of the two modes of recognition for the literal scheme: the automaton of the run of the scheme is functional at every state the run reaches |

## What is proved

* **The semantics.**  `Quiver/Syntax.lean` through `Quiver/Recognize.lean`
  give the syntax, the evaluation, the matching, the rewriting and the
  recognition of the language, following the reference implementation.

* **The budget.**  `Quiver/Budget.lean` gives the budget of a run: the record
  `Budget`, whose three fields are the fuel of the evaluation of a term, the
  fuel of the application of the clauses of the rules, and the number of
  transitions the run may follow.  The budget is a *parameter* of the
  semantics, and not a constant of it: every function that spends a budget
  takes the record as its last argument, and the theorems of the package hold
  for every budget.  The conditions the theorems ask of a counter machine are
  relative to the budget the run is given: `CounterMachine.FitsBudget` says
  that its counters fit in the budget of the evaluator, and
  `CounterMachine.Encodable` adds the well-formedness of the machine.  The
  budget the encoding of a machine needs is derived from the machine, and is
  `CounterMachine.budget`; the theorems that state Turing-completeness itself
  use it, and have no condition on the budget of the run.

* **The fuel of the evaluation.**  `Quiver/EvalMono.lean` proves that the fuel
  of the evaluation does not change the outcome: an evaluation that succeeds
  with a given fuel succeeds with any larger fuel, and it gives the *same*
  value, the same automaton and the same trace (`evalExpr_mono`).  The proof is
  a strong induction on the fuel, and it is mutual, because the evaluation of
  a sequence evaluates its items with the same function.

* **The fuel of the rewriting.**  `Quiver/RewriteMono.lean` proves that the fuel
  of the rewriting does not change the outcome either: an application of
  clauses that succeeds with a given fuel succeeds with any larger fuel, and
  it gives the *same* environment, the same automaton and the same trace
  (`applyClauses_mono`).  The proof is a strong induction on the fuel, and it
  is mutual over the four functions of the rewriting: the application of a
  list of clauses, the application of one clause, the application of a sweep,
  and the firings of a sweep.

  The two monotonicities above are the monotonicities of the two functions,
  and not of the whole run: a budget whose fuel of the rewriting is too small
  keeps the rules of the program from firing, and the run of a program whose
  rules do not fire may well not terminate, where the run with a larger fuel
  does terminate.  The theorems of the undecidability therefore ask for the
  run to terminate with every budget whose fuels are above the thresholds that
  the program needs, and not with every budget.

* **The number of transitions.**  `Quiver/RunMono.lean` proves that the number
  of transitions the run may follow does not change its outcome either: a run
  that terminates within a given number of transitions terminates with the
  same result, and with the same trace, when it is allowed any larger number
  of transitions (`recognizeAux_mono`).  The proof is a strong induction on
  the number of transitions, and it is mutual over the three functions of the
  run: the recognition, the loop that reads the input, and the closure that
  follows the internal transitions.  `Quiver/RunCong.lean` completes the
  picture: it proves that the semantics reads the budget through its fuels
  only (`recognizeAux_cong`), so that the number of transitions is the only
  part of the budget whose increase never changes the behaviour of the run,
  and it states the theorem at the level of the budget (`recognize_mono`,
  `acceptedResult_mono`).

* **The finiteness of the rewriting.**  `Quiver/RewriteFinite.lean` gives the
  rewriting of a step *without* a fuel: the application of a list of clauses,
  of one clause, of a sweep, and the firings of a sweep, are a well-founded
  recursion, whose measure is the size of the tree of the clauses and the
  number of the firings that are left.  The recursion ends because the tree
  of the clauses is finite, and because the firings of a sweep are collected
  before the first firing, so their number is the number of the transitions of
  the automaton when the sweep starts.  The outcome of an application carries
  the fuel that the application needs, and the theorem `fuel_correspondence`
  says that the bounded application succeeds with a fuel of `f` exactly when
  the unbounded one succeeds and `f` is greater than that fuel.  The theorems
  `applyClauses_finite`, `applyClause_finite`, `applySweep_finite` and
  `sweepFirings_finite` then say that the bounded application reaches the
  result of the unbounded one after a finite number of fuel units, and stays
  there: the rewriting of a step is always finite, and the fuel of the
  rewriting is an artefact of the formalisation and not a bound of the
  language.

* **The divergence of an evaluation.**  `Quiver/Divergence.lean` makes a
  difference between the interpreter and the bounded model of the
  formalisation explicit: the interpreter evaluates the terms of the rules
  without a bound of their own, and the evaluation of a term may never end.
  The module gives the self-application, the term that applies a closure to
  itself, and proves that its evaluation fails at *every* fuel
  (`evalExpr_omega_none`), so that the term has no value in the unbounded model
  either.  In the bounded model a rule whose term fails to evaluate does not
  fire.

* **The divergence gap.**  `Quiver/EvalUnbounded.lean` gives the evaluation of
  the terms *without* a fuel: the unbounded evaluation is the limit of the
  bounded evaluations, the evaluation with a fuel that succeeds, and the
  theorem `evalUnboundedExpr_none_iff` states the divergence gap exactly: the
  unbounded evaluation of a term fails if and only if its evaluation fails at
  every fuel.  The term has no value in the unbounded model if and only if it
  has none in the bounded one, and the fuel of the evaluation is not what makes
  the difference.  The module also says that the first-order fragment has no
  divergence at all: the theorem `evalUnboundedExpr_firstOrder` says that the
  unbounded evaluation of a first-order term is decided by the bounded
  evaluation with the fuel of the depth of the term, so such a term either has
  a value or fails for a type reason, but it never diverges.

* **The rewriting without a fuel of the evaluation.**  `Quiver/RewriteUnbounded.lean`
  is a *parallel* module: it does not touch `Quiver/RewriteFinite.lean`, and it
  gives the rewriting of a step with a **parameterised evaluator**.  The
  application of the clauses, of one clause, of a sweep and the firings of a
  sweep are given with an evaluator as a parameter, and the fuel of the
  evaluation is not among the arguments: the evaluator is what evaluates the
  terms of the clauses, and the unbounded evaluator of the module
  `Quiver/EvalUnbounded.lean` is the evaluator of the reference implementation.
  The two models agree: the application without a fuel succeeds with a result
  if and only if the bounded application succeeds with the same result
  (`applyClausesFiniteUnbounded_eq_some_iff`), and the application without a
  fuel fails if and only if the bounded application fails at every fuel of the
  rewriting and at every fuel of the evaluation
  (`applyClausesFiniteUnbounded_none_iff`): the divergence of the rewriting is
  the divergence of the evaluations of its terms, and nothing else.  The proof
  uses the monotonicity of the rewriting in the fuel of the evaluation
  (`eval_fuel_mono`), which the module proves as well.

* **The first-order fragment of the language.**  `Quiver/FirstOrder.lean`
  isolates the part of the language for which the fuel of the evaluation is
  not needed at all.  A term that mentions no function (no abstraction and no
  application) is evaluated by a recursion on the term, and the module proves
  that the evaluation of such a term does not change when the fuel grows, as
  soon as the fuel is at least the depth of the term
  (`evalExpr_firstOrder_stable`), and that it gives the same result with any
  larger fuel (`evalExpr_firstOrder_mono`).  The module then applies the
  theorem to the encoding of a counter machine: the terms of the encoding
  mention no function, and their depth is at most the number of the counters
  of the machine plus five (`encoding_terms_firstOrder`), so the fuel of the
  evaluation the budget of the machine gives (the number of the counters plus
  eight) is more than enough: the evaluation of the pattern and of the term
  of the internal transition with the fuel of their depth gives the same
  result as the evaluation with the fuel of the budget
  (`eval_machinePattern_depth` and `eval_machineTerm_depth`).  The constant
  eight of `CounterMachine.budget` is thus an artefact of the bounded model,
  and not a bound of the language.

* **The congruence of the run in the evaluations.**  `Quiver/EvalFuel.lean`
  proves that the run reads the fuel of the evaluation only through the
  evaluations it performs: two budgets that evaluate the terms of the rules of
  the program the same way give the same run, with the same answer and the
  same trace (`recognize_stable`, `acceptedResult_stable`).  The hypothesis is
  the stability of the evaluations (`EvalStableAt`), of the clauses of the
  rules (`ClauseStableAt`) and of the strategy (`StrategyStableAt`), and the
  proof carries it along the four functions of the rewriting and the four
  functions of the run.  The terms of the first-order fragment are evaluated
  the same way by every budget whose fuel is large enough
  (`clauseStableAt_of_firstOrder`), and the answer of the run of the encoded
  program of a counter machine does not depend on the fuel of the evaluation
  as soon as the fuel is at least the number of the counters of the machine
  plus five (`acceptedResult_encoded_cong`,
  `acceptedResult_encoded_budget_cong`).  The fuel of the evaluation is thus an
  artefact of the bounded model, and not only for the terms that mention no
  function, but for the run as a whole.

* **The trace is a certificate.**  `Quiver/TraceCert.lean` gives the trace of a
  run a stronger meaning: a trace is a *certificate* of the outcome of the
  run.  A certificate is a list of steps, one per transition the run follows,
  and each step records the state the run was at, the label it read, the
  transition it found and the state it reached.  The module gives the
  *certified run*, the mirror of the run that keeps its certificate, and proves
  that the two agree: the certified run follows the same steps, and its trace
  is the trace of the run (`cert_agree`).  The certificate is finite data that
  can be checked against the program: the checker replays the run with as many
  transitions as the certificate has entries, and compares the steps it
  observes with the steps the certificate claims.  The checker is sound (a
  certificate that checks certifies the outcome of the run,
  `checkCert_sound`) and complete (every run that terminates has a
  certificate that checks, `checkCert_complete_run`).  The module also proves
  that the certified run and the run terminate together (`cert_terminate`):
  the certified run does not terminate when the run does not, and the run does
  not terminate when the certified run does not.  The rendering of the
  certificate is the trace of the run (`certRun_render`), so the certificate is
  as good as the trace it replaces.

* **Type-safety.**  `Quiver/TypeSafe.lean` proves `typeSafe`: a rule only
  fires when the type of its pattern is compatible with the type of the
  subject, so that the rewriting preserves the types.

* **The examples.**  `Quiver/Examples.lean` proves, by computation, that every
  result, every trace and every example program behaves as the reference
  implementation prints it, including the `counter-machine.quiver` program
  and the `aaz` trace.  The five other example programs of the reference
  implementation (`fresh.quiver`, `input.quiver`, `symbols.quiver`,
  `nondet-repeat.quiver` and `nondet-strategy.quiver`) are transcribed in
  `Quiver/Programs.lean` and checked in `Quiver/Examples.lean` as well; the
  parser reads their texts, and `Quiver/ParserExamples.lean` checks that the
  parsed programs are the transcriptions.

* **Turing-completeness.**  `Quiver/Counter.lean` gives the counter machines
  and their uniform encoding; `Quiver/Turing.lean` proves that the encoded
  program accepts the encoded word when the machine accepts it, and
  `Quiver/TuringFaithful.lean` proves the converse: the outcome of the
  encoded program is the outcome of the machine, so the encoded program
  rejects the encoded word exactly when the machine rejects it.  The
  hypotheses are the relation `Computation` between a machine and the chain of
  its configurations, and, through `CounterMachine.runTo`, the run of the
  machine with a budget.  The word is read in unary: the machine reads the
  length of the word.  The theorems are relative to the budget of the run:
  they hold for every budget in which the machine is encodable, and the
  budget the encoding of a machine needs is `CounterMachine.budget`, so the
  theorem of Turing-completeness itself (`turing_completeness` in
  `Quiver/Unbounded.lean`) has *no* condition on the budget of the run.

* **The number of transitions the simulation needs.**  `Quiver/Steps.lean`
  shows that the simulation of a counter machine is efficient: the run of the
  encoded program needs one transition per symbol of the word, one per
  instruction of the machine, and two more besides.  The chain of the
  configurations carries one configuration per instruction the machine
  executes, the halt counting as one, so that a machine whose computation is
  a chain of `k` configurations, run on a word of `n` symbols, needs
  `n + k + 2` transitions (`CounterMachine.steps_suffice`).  The converse
  holds as well: a run that accepts within a given number of transitions
  yields a computation of the machine that fits in that number
  (`CounterMachine.steps_needed`).

* **The undecidability of the termination.**  `Quiver/Unbounded.lean` drops
  the number of steps of the run and asks when the *unbounded* computation of a
  program terminates.  The module proves the reduction: the unbounded
  computation of the encoded program terminates exactly when the machine
  halts (`turing_completeness`), and a decision procedure for the termination
  of Quiver programs would decide the halting problem for counter machines
  (`TerminationDecider.decidesHalting`).  The last step is the
  classical theorem of Minsky, which the module takes as a hypothesis; the
  module does not reprove it.

* **The thresholds of the termination are necessary.**  `Quiver/Sharpness.lean`
  proves that the thresholds of the predicate `Terminates` cannot be dropped:
  there is a program whose run terminates with every budget whose fuels are
  above the thresholds the program needs, and whose run does *not* terminate
  with any budget whose fuel of the rewriting is below its threshold, whatever
  the number of transitions the run is allowed to follow
  (`Terminates_needs_thresholds`).  The program of the witness has one
  accepting state with an internal transition that leaves the state for
  itself, and one rule that removes that transition; the closure of the state
  ends only when the rule has fired, and the rule needs a fuel of rewriting of
  two (the number of its clauses plus one) and a fuel of evaluation of
  three.  With a smaller fuel of rewriting the rule does not fire, the
  internal transition stays, and the closure follows it for ever.

* **The budget is an artefact.**  `Quiver/BudgetIndependent.lean` shows that
  the *answer* of the run of the encoded program does not depend on the budget
  the run is given: for every two budgets in which the machine is encodable,
  the encoded program accepts the encoded word under one of them if and only
  if it accepts it under the other (`CounterMachine.accepts_budgetIndependent`),
  and the answer is the outcome of the computation of the machine
  (`CounterMachine.answer_of_budget`).  The module contrasts the bounded and
  the unbounded questions: the question of whether a run accepts with a given
  budget is decidable, since the semantics of the language is executable
  (`boundedDecide_correct`), and the question of whether it accepts with any
  number of transitions is not (`no_unbounded_decider`, given the theorem of
  Minsky).

* **The adequacy of the non-deterministic mode.**  `Quiver/Nondet.lean` proves
  that the two modes of the interpreter agree when the automaton of the run is
  *functional* at the state the run is at, that is, when at most one of its
  transitions leaves that state on any given label: the non-deterministic
  recognition of such a program is the deterministic recognition of it, trace
  included (`recognizeNondet_eq_recognize`).  The hypothesis is an invariant
  of the run (`RunInvariant`): the automaton of the path is functional at the
  state the path is at, and the step of the path keeps the invariant.
  `Quiver/NondetAdequate.lean` applies the theorem to the encoded program of
  a counter machine: the automaton of the encoded program has three
  transitions with three different keys, two of them leaving the loading
  state, on the loading symbol and on the marker, and one leaving the state
  of the machine, on the internal marker; they leave two different states,
  and the invariant `EncodedRun` holds along the run.  The theorem
  `acceptedResultNondet_eq_some_iff` says that the non-deterministic
  recognition of the encoded program accepts the encoded word exactly when the
  machine accepts the word it reads, and the theorems
  `turing_completeness_nondet` and `turing_completeness_accepts_nondet` are
  the reduction and the theorem of Turing-completeness in the
  non-deterministic mode; neither of them has a condition on the budget of
  the run.

* **The diagonal argument.**  `Quiver/Diagonal.lean` proves the diagonal
  argument itself, and does not take Minsky's theorem as a hypothesis.  The
  module gives the code of a machine (`encodeMachine`, `decodeMachine`, and
  the round trip `decodeMachine_encodeMachine`), the linking of two machines
  (`linkMachine`, with the theorems `link_reject_halts` and
  `link_accept_diverges`, which say that the linked machine halts exactly when
  the machine it links rejects), and the contradiction `diagonal_contradiction`.
  The theorem `no_diagonal_decider` says that no counter machine decides
  whether the machine of a code halts on the input that is the code itself,
  and `no_diagonal_termination_decider` says the same for the termination of
  the encoded program, which `diagonal_termination_iff` shows to be the same
  problem.  The decision procedure of the argument is a counter machine, which
  is the level at which the argument lives.  The two theorems
  about the termination have no condition on the budget of the run either.

* **The literal scheme.**  `Quiver/Literal.lean` mechanises the scheme of the
  encoding: the machine it encodes (an instruction may have several cases,
  and the first case whose test holds is the one that applies), the program
  the scheme gives (the automaton of the mapping, the rules, the strategy),
  and the check that the program of the example is exactly that program.  The
  check is an equation that holds by `rfl`, so it checks the text of the
  program and not only its behaviour.
  `Quiver/LiteralSim.lean` proves that the rules of the program fire as the
  machine steps, and `Quiver/LiteralRun.lean` closes the argument: the theorem
  `acceptedResult_qcomputation` says that the program accepts the word when
  the machine accepts it, and the theorem
  `articleMachine_acceptedResult` is the same statement for the program of
  the example, `counter-machine.quiver`, and the machine of the example.  The
  budget of the run is derived from the machine, as `QMachine.budget` says, and
  the only part of it the theorem leaves free is the number of transitions.

  `Quiver/LiteralNondet.lean` shows that the two modes of the interpreter
  agree on the program of the scheme: the automaton of the run of the scheme is
  *functional* at every state the run reaches, because the insertion of a
  transition clears the transitions that have the same key, and so the keys of
  the transitions of the automaton are always distinct.  The module states this
  as the invariant `LiteralRun`, which has the three phases of the run (the
  loading phase, the phase of the machine and the terminal phase), and proves
  that the step of the run keeps it.  The theorem
  `literal_acceptedResultNondet_eq_recognize` is the agreement of the two
  modes for the scheme, trace included, and the theorems
  `literal_acceptedResultNondet_qcomputation` and
  `literal_unbounded_terminates_nondet` are the adequacy of the
  non-deterministic mode for the scheme.

* **The cycle guard.**  `Quiver/Guard.lean` gives the guard that refuses the
  programs whose internal transitions contain a cycle that the rules of the
  active strategy cannot break: the analysis of the rules, which says whether
  a rule may rewrite an internal transition, and the search of the cycle,
  which follows the first internal transition that leaves a state.  The
  analysis is the *corrected* one: a variable in the symbol position of a
  transition may denote the internal marker, and so may a set variable, and a
  key that is not a pair may be the key of an internal transition.  The
  modules `Quiver/GuardSound.lean`, `Quiver/GuardClauses.lean` and
  `Quiver/GuardCycle.lean` prove that the refusal is sound: the rewriting
  keeps the internal transitions of the automaton, the closure follows them,
  and so the closure of the start state never ends, and the program never
  accepts.  The theorem is `recognize_none_of_cycle`.  The module
  `Quiver/GuardNondet.lean` proves the same for the non-deterministic mode,
  where the closure follows *every* internal transition that leaves a state
  and not only the first one: the frontier of the closure always keeps a path
  at a state of the cycle, and that path always has an internal transition,
  and so the closure never comes to rest.  The theorems are
  `recognizeNondet_none_of_cycle` and `guard_refusal_never_accepts`, the
  latter being the conjunction of the two modes.  The reference
  implementation has three holes in its analysis (it does not follow a
  binding into a removal, it does not follow a binding into the key of an
  insertion, and it rules the set variable out), and the guard of the
  formalisation closes them; the examples of `Quiver/GuardExamples.lean`
  check the analysis and the search on the programs that expose them, and
  check the refusal in both modes.

* **The generator of fresh states.**  `Quiver/Fresh.lean` gives the generator
  of the fresh states and proves the theorems about it: the name it mints
  depends only on the number of the names the automaton has already minted,
  two automata that have minted the same number of names mint the same name,
  the states of the automaton grow when the generator is used, and the
  generator does not consult the states the automaton declares, so the name it
  mints may collide with one of them.

* **The interactive loop.**  `Quiver/Repl.lean` mechanises the registry of the
  commands of the loop and the completion of the line the user is typing, in
  the four lanes of the loop.  The module proves the two lemmas about the
  completion: the soundness of the completion (every candidate of the argument
  lane is a word the command accepts) and the prefix property (every
  candidate begins with the word at the cursor, in every lane but the file
  lane).

* **The loader.**  `Quiver/Loader.lean` mechanises the loader of the reference
  implementation: the composition of the parser, the resolver of the `include`
  directives, the builder of the automaton and the selector of the strategy.
  The parser, the file system and the canonicalisation of the paths are
  parameters, so the determinism of the loader holds for every parser; the
  module proves it, and proves that the last of the strategies that carry a
  label is the active one, as the reference implementation does.  The module
  also gives the state of a session and proves the agreement of the surfaces:
  the run of a program, the report of the session and the inspection of the
  program describe the same program, because they all read it through the one
  loader.  The examples of `Quiver/LoaderExamples.lean` check the loader on
  concrete programs, with a fixture parser: a file is merged once, and a
  missing or circular include makes the loader fail.

* **The parser.**  `Quiver/Parser.lean` mechanises the parser of the reference
  implementation: the lexer, which reads the text of a program and gives its
  tokens, and the recursive-descent parser, which reads the tokens and gives
  the declarations of the program.  The parser is the `Parser` the loader
  expects, so the loader and the parser compose: `Quiver/ParserExamples.lean`
  loads a program that includes another one with the parser of the language.
  The parser also checks the terms whose meaning is restricted, as the
  reference implementation does after the parse: the reserved word `epsilon`
  denotes the internal marker in the symbol slot of a transition and a state
  elsewhere, and the generator `fresh-state()` is no pattern.

  The examples of `Quiver/ParserExamples.lean` run the parser on the texts of
  the example programs and check that the automaton it builds, the rules
  it reads and the trace of its run are the ones of the hand-written
  transcriptions of `Quiver/Programs.lean`, which are the oracle; the traces
  are the ones of the reference implementation, byte for byte.  The check is
  the strongest one the package offers about the example programs: it
  goes through the parser, the builder of the automaton, the matcher, the
  rewriter and the recogniser.  It also caught two defects of the
  transcriptions, which are now faithful: the target of an insertion may be a
  variable of the pattern, and not the state the pattern matches.

## Citing

Every part of the project is archived on Zenodo, and every part has a DOI of
its own:

| Work | Where it is |
|---|---|
| The paper (preprint) | [10.5281/zenodo.25138881](https://doi.org/10.5281/zenodo.25138881) |
| This formalisation | [10.5281/zenodo.25149728](https://doi.org/10.5281/zenodo.25149728), [release `v0.1.0`](https://github.com/cereda/quiver-lean/releases/tag/v0.1.0) |
| The reference implementation | [10.5281/zenodo.25149560](https://doi.org/10.5281/zenodo.25149560), [release `v3.0.2`](https://github.com/cereda/quiver/releases/tag/v3.0.2) |
| The Rust implementation | [10.5281/zenodo.25149735](https://doi.org/10.5281/zenodo.25149735), [release `v3.0.2`](https://github.com/cereda/ruiver/releases/tag/v3.0.2) |

The formalisation is cited as:

```bibtex
@misc{cereda2026quiverlean,
  author    = {Cereda, Paulo Roberto Massa},
  title     = {Quiver: a Lean 4 formalisation of a term-rewriting language for adaptive automata},
  month     = dec,
  year      = 2026,
  version   = {0.1.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25149728},
  url       = {https://doi.org/10.5281/zenodo.25149728},
}
```

and the paper it formalises is cited as:

```bibtex
@misc{cereda2026quiver,
  author    = {Cereda, Paulo Roberto Massa},
  title     = {Quiver: a term-rewriting language for adaptive automata},
  month     = dec,
  year      = 2026,
  version   = {v1},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25138881},
  url       = {https://doi.org/10.5281/zenodo.25138881},
}
```

The same metadata is in [`CITATION.cff`](CITATION.cff): GitHub renders it under
"Cite this repository", and Zenodo reads it when it archives a release.

## The licence

The package is free software, under the GNU General Public License, version 3
or later.  The source of the interpreter of the language is under the same
licence.
