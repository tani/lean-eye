module
public import Lean

@[expose] public section

namespace Eye.Resolution

/-- An amortized constant-time FIFO. `back` is stored in reverse order. -/
structure Queue (α : Type) where
  front : List α := []
  back : List α := []

namespace Queue

def pushMany (q : Queue α) (xs : List α) : Queue α :=
  { q with back := xs.reverseAux q.back }

def pop? (q : Queue α) : Option (α × Queue α) :=
  match q.front with
  | x :: xs => some (x, ⟨xs, q.back⟩)
  | [] =>
    match q.back.reverse with
    | [] => none
    | x :: xs => some (x, ⟨xs, []⟩)

def toList (q : Queue α) : List α := q.front ++ q.back.reverse

@[simp] theorem toList_pushMany (q : Queue α) (xs : List α) :
    (q.pushMany xs).toList = q.toList ++ xs := by
  simp [pushMany, toList, List.reverseAux_eq, List.append_assoc]

theorem pop?_spec (q : Queue α) :
    match q.pop? with
    | none => q.toList = []
    | some (x, q') => q.toList = x :: q'.toList := by
  cases q with
  | mk front back =>
    cases front with
    | nil =>
      cases h : back.reverse with
      | nil => simp [pop?, toList, h]
      | cons x xs => simp [pop?, toList, h]
    | cons x xs => simp [pop?, toList]

end Queue

/-- A found result is terminal; a pending queue can be resumed with more fuel. -/
inductive FairState (α : Type) where
  | found (value : α)
  | pending (queue : Queue α)

def fairStep (next : α → List α) (solved : α → Bool) : FairState α → FairState α
  | .found x => .found x
  | .pending q =>
    match q.pop? with
    | none => .pending q
    | some (x, q') =>
      if solved x then .found x else .pending (q'.pushMany (next x))

def fairRun (next : α → List α) (solved : α → Bool) : Nat → FairState α → FairState α
  | 0, s => s
  | n + 1, s => fairRun next solved n (fairStep next solved s)

@[simp] theorem fairRun_found (next : α → List α) (solved : α → Bool)
    (n : Nat) (x : α) : fairRun next solved n (.found x) = .found x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [fairRun, fairStep] using ih

/-- Running in two chunks gives the same result as running their combined fuel. -/
theorem fairRun_resume (next : α → List α) (solved : α → Bool)
    (m n : Nat) (s : FairState α) :
    fairRun next solved (m + n) s = fairRun next solved n (fairRun next solved m s) := by
  induction m generalizing s with
  | zero => simp [fairRun]
  | succ m ih => simpa [Nat.succ_add, fairRun] using ih (fairStep next solved s)

/-- Finite reachability in the expansion graph, including the root itself. -/
inductive FairReachable (next : α → List α) (root : α) : α → Prop where
  | root : FairReachable next root root
  | step {x y} : FairReachable next root x → y ∈ next x → FairReachable next root y

private theorem pop_of_toList (q : Queue α) (x : α) (xs : List α)
    (h : q.toList = x :: xs) :
    ∃ q', q.pop? = some (x, q') ∧ q'.toList = xs := by
  have spec := q.pop?_spec
  cases hp : q.pop? with
  | none => simp [hp, h] at spec
  | some p =>
    rcases p with ⟨y, q'⟩
    simp only [hp] at spec
    rw [h] at spec
    cases spec
    exact ⟨q', rfl, rfl⟩

/-- Every queued element is eventually examined, unless an earlier solution is found. -/
theorem fairRun_visit (next : α → List α) (solved : α → Bool)
    (pre : List α) (x : α) :
    ∀ (suffix : List α) (q : Queue α), q.toList = pre ++ x :: suffix →
      (∃ n y, fairRun next solved n (.pending q) = .found y ∧ solved y = true) ∨
      (∃ n q', fairRun next solved n (.pending q) = .pending q' ∧
        solved x = false ∧ ∀ y, y ∈ next x → y ∈ q'.toList) := by
  induction pre with
  | nil =>
    intro suffix q h
    simp only [List.nil_append] at h
    obtain ⟨q', hp, hq⟩ := pop_of_toList q x suffix h
    cases hs : solved x with
    | false =>
      right
      refine ⟨1, q'.pushMany (next x), ?_, rfl, ?_⟩
      · simp [fairRun, fairStep, hp, hs]
      · intro y hy
        simp [hq, hy]
    | true =>
      left
      exact ⟨1, x, by simp [fairRun, fairStep, hp, hs], hs⟩
  | cons a pre ih =>
    intro suffix q h
    obtain ⟨q', hp, hq⟩ := pop_of_toList q a (pre ++ x :: suffix) h
    cases hs : solved a with
    | true =>
      left
      exact ⟨1, a, by simp [fairRun, fairStep, hp, hs], hs⟩
    | false =>
      have hqueue : (q'.pushMany (next a)).toList =
          pre ++ x :: (suffix ++ next a) := by
        simp [hq, List.append_assoc]
      rcases ih (suffix ++ next a) (q'.pushMany (next a)) hqueue with hf | hpending
      · obtain ⟨n, y, hr, hy⟩ := hf
        left
        refine ⟨n + 1, y, ?_, hy⟩
        simpa [fairRun, fairStep, hp, hs] using hr
      · obtain ⟨n, q'', hr, hx, hy⟩ := hpending
        right
        refine ⟨n + 1, q'', ?_, hx, hy⟩
        simpa [fairRun, fairStep, hp, hs] using hr

/-- A reachable node is eventually queued unless a solution was found first. -/
theorem fairRun_reachable (next : α → List α) (solved : α → Bool)
    (q : Queue α) (root x : α) (hroot : root ∈ q.toList)
    (h : FairReachable next root x) :
    (∃ n y, fairRun next solved n (.pending q) = .found y ∧ solved y = true) ∨
    (∃ n q', fairRun next solved n (.pending q) = .pending q' ∧ x ∈ q'.toList) := by
  induction h with
  | root =>
    right
    exact ⟨0, q, rfl, hroot⟩
  | @step x y hr hy ih =>
    rcases ih with hf | hpending
    · exact Or.inl hf
    · obtain ⟨m, q', hm, hx⟩ := hpending
      obtain ⟨pre, suffix, heq⟩ := List.mem_iff_append.mp hx
      rcases fairRun_visit next solved pre x suffix q' heq with hf | hpending
      · obtain ⟨n, z, hn, hz⟩ := hf
        left
        refine ⟨m + n, z, ?_, hz⟩
        rw [fairRun_resume, hm]
        exact hn
      · obtain ⟨n, q'', hn, _, hnext⟩ := hpending
        right
        refine ⟨m + n, q'', ?_, hnext y hy⟩
        rw [fairRun_resume, hm]
        exact hn

/-- Finite branching and terminating expansion are embodied by `next : α → List α`.
No bound on the number of states or path length is required. -/
theorem fairRun_complete (next : α → List α) (solved : α → Bool)
    (q : Queue α) (root goal : α) (hroot : root ∈ q.toList)
    (h : FairReachable next root goal) (hgoal : solved goal = true) :
    ∃ fuel result, fairRun next solved fuel (.pending q) = .found result ∧
      solved result = true := by
  rcases fairRun_reachable next solved q root goal hroot h with hf | hpending
  · exact hf
  · obtain ⟨m, q', hm, hg⟩ := hpending
    obtain ⟨pre, suffix, heq⟩ := List.mem_iff_append.mp hg
    rcases fairRun_visit next solved pre goal suffix q' heq with hf | hpending
    · obtain ⟨n, result, hn, hs⟩ := hf
      refine ⟨m + n, result, ?_, hs⟩
      rw [fairRun_resume, hm]
      exact hn
    · obtain ⟨_, _, _, hn, _⟩ := hpending
      rw [hgoal] at hn
      contradiction

/-- The usual singleton-root entry point. -/
theorem fairRun_complete_root (next : α → List α) (solved : α → Bool)
    (root goal : α) (h : FairReachable next root goal) (hgoal : solved goal = true) :
    ∃ fuel result, fairRun next solved fuel (.pending (Queue.pushMany {} [root])) =
      .found result ∧ solved result = true := by
  apply fairRun_complete next solved _ root goal _ h hgoal
  simp [Queue.toList, Queue.pushMany]

/-- A bounded depth-first slice of one FIFO item. A work item may itself
be a suspended choice point. Remaining work goes to the back of the FIFO. -/
def burst (next : α → List α) (solved : α → Bool) : Nat → List α → Option α × List α
  | 0, xs => (none, xs)
  | _+1, [] => (none, [])
  | k+1, x :: xs => if solved x then (some x, []) else burst next solved k (next x ++ xs)

section
variable (next : α → List α) (solved : α → Bool) (k : Nat)

def burstNext (x : α) := (burst next solved (k+1) [x]).2
def burstSolved (x : α) := (burst next solved (k+1) [x]).1.isSome

private def Wins (x : α) : Prop :=
  ∃ y, FairReachable (burstNext next solved k) x y ∧ burstSolved next solved k y = true

private def Progress (result : Option α × List α) : Prop :=
  result.1.isSome = true ∨ ∃ y ∈ result.2, Wins next solved k y

private def Live (x : α) : Prop :=
  ∀ n xs, x ∈ xs → Progress next solved k (burst next solved n xs)

private theorem extend_path {x y z : α} (edge : y ∈ next x)
    (path : FairReachable next y z) : FairReachable next x z := by
  induction path with
  | root => exact .step .root edge
  | step _ h ih => exact .step ih h

/-- In the middle of a slice the successful branch can move forward, or
wait behind other work. Either it wins now or it survives the boundary. -/
private theorem live_of_step (x : α)
    (h : solved x = true ∨ ∃ y ∈ next x, Live next solved k y) : Live next solved k x := by
  have head : ∀ n xs, Progress next solved k (burst next solved (n+1) (x :: xs)) := by
    intro n xs
    rw [burst]
    split
    · exact .inl rfl
    · rcases h with done | ⟨y, hy, live⟩
      · contradiction
      · exact live n _ (List.mem_append_left _ hy)
  have win : Wins next solved k x := by
    rcases head k [] with yes | ⟨y, hy, z, hz, yes⟩
    · exact ⟨x, .root, yes⟩
    · exact ⟨z, extend_path _ hy hz, yes⟩
  intro n xs hx
  induction n generalizing xs with
  | zero => exact .inr ⟨x, hx, win⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact head n xs
      · rw [burst]
        split
        · exact .inl rfl
        · exact ih _ (List.mem_append_right _ hx)

/-- A positive, fixed local quantum preserves completeness for the
*original* finite paths, not only for paths in the graph of slices. -/
theorem fairRun_complete_burst (root goal : α)
    (path : FairReachable next root goal) (done : solved goal = true) :
    ∃ fuel x, fairRun (burstNext next solved k) (burstSolved next solved k) fuel
      (.pending (Queue.pushMany {} [root])) = .found x ∧ burstSolved next solved k x = true := by
  have live : Live next solved k goal → Live next solved k root := by
    clear done
    induction path with
    | root => exact id
    | step _ edge ih => exact fun h => ih (live_of_step next solved k _ (.inr ⟨_, edge, h⟩))
  have hr := live (live_of_step next solved k goal (.inl done))
  rcases hr 0 [root] (by simp) with bad | ⟨x, hx, y, reach, yes⟩
  · contradiction
  · have : x = root := by simpa [burst] using hx
    subst x
    exact fairRun_complete_root _ _ _ _ reach yes

end
end Eye.Resolution
