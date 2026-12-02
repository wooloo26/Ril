namespace AccessModel.ResultInspection

abbrev Path := List Nat

structure Constructor where
  path : Path
  tag : String
  obligation : Option Nat := none

structure World where
  constructors : List Constructor
  pending : List Nat

def receive (constructors : List Constructor) : World :=
  ⟨constructors, constructors.filterMap Constructor.obligation⟩

structure Arm where
  tests : List (Path × String)
  guard : Bool := true

/-- A constructor test examines its own tag even when it fails. Testing
a containing tag reaches the payload tests only when it succeeds. -/
def test (world : World) : List (Path × String) → Bool × List Nat
  | [] => (true, [])
  | (path, expected) :: remaining =>
    match world.constructors.find? (·.path == path) with
    | none => (false, [])
    | some current =>
      let inspected := current.obligation.toList
      if current.tag == expected then
        let (matched, nested) := test world remaining
        (matched, inspected ++ nested)
      else (false, inspected)

def inspections (world : World) : List Arm → List Nat
  | [] => []
  | arm :: remaining =>
    let (matched, inspected) := test world arm.tests
    if matched && arm.guard then inspected
    else inspected ++ inspections world remaining

def canExit (world : World) (arms : List Arm) : Bool :=
  let inspected := inspections world arms
  world.pending.all (inspected.contains ·)

/-- Testing visited positions removes their obligations from the world. -/
def inspectVisited (world : World) (visited : List Path) : World :=
  let inspected := visited.flatMap (fun path => (test world [(path, "Ok")]).2)
  { world with pending := world.pending.filter (!inspected.contains ·) }

/-- Returning a collection transfers all obligations still in its graph,
including unvisited positions. -/
def canExitAfterCoverage (world : World) (visited returned : List Path) : Bool :=
  let moved := world.constructors.filterMap fun node =>
    if returned.any (fun rootPath => rootPath.isPrefixOf node.path) then node.obligation else none
  (inspectVisited world visited).pending.all (moved.contains ·)

def canExitAfterTraversal (world : World) (indices : List Nat) : Bool :=
  canExitAfterCoverage world (indices.map fun index => [index]) []

/-- Propagation either continues or transfers the failed value to a normal
exit. Any remaining obligation must be among that value's constructors. -/
def canPropagate (world : World) : Bool :=
  match world.constructors.find? (·.path.isEmpty) with
  | some root =>
    if root.tag == "Err" || root.tag == "None" then
      let returned := world.constructors.filterMap Constructor.obligation
      world.pending.all (returned.contains ·)
    else true
  | none => false

end AccessModel.ResultInspection
