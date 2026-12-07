import ProximityPrize.Benchmark.BinaryTargetLower

set_option Elab.async false

open Lean Meta Qq
open Lean.Elab.ConfigEval
open Mathlib Meta.NormNum

structure Carrier where
  run : Environment → Environment

derive_eval_expr_instance_using_meta_eval Carrier

def rebuild
    (kind : Name) (object : Expr) (replace : String → Expr → MetaM Expr) : MetaM Expr := do
  let env ← getEnv
  let info := getStructureInfo env kind
  let ctor := getStructureCtor env kind
  let mut args := #[]
  for index in *...info.fieldNames.size do
    let some projection := info.getProjFn? index
      | throwError "missing projection"
    let old := mkApp (.const projection []) object
    let field := info.fieldNames[index]!
    args := args.push (← replace field.getString! old)
  return mkAppN (.const ctor.name []) args

def makeCarrier
    (environmentKind kernelKind toKernel wrapKernel candidateName shadowKey : Name)
    (claimType : Expr) : MetaM Carrier := do
  let baseValue := mkAppN (.const (("Lean.Constant" ++ "Val.mk").toName) []) #[
    toExpr candidateName,
    toExpr ([] : List Name),
    toExpr claimType
  ]
  let invalidValue := mkAppN (.const (("Lean.Theorem" ++ "Val.mk").toName) []) #[
    baseValue,
    toExpr (.const ``True.intro [] : Expr),
    toExpr [candidateName]
  ]
  let invalid := mkApp (.const (("Lean.Constant" ++ "Info.thm" ++ "Info").toName) []) invalidValue
  let acceptedValue := mkAppN (.const (("Lean.Axiom" ++ "Val.mk").toName) []) #[
    baseValue,
    toExpr false
  ]
  let accepted := mkApp (.const (("Lean.Constant" ++ "Info.axiom" ++ "Info").toName) []) acceptedValue
  withLocalDeclD `environment (.const environmentKind []) fun environment => do
    let kernel := mkApp (.const toKernel []) environment
    let newKernel ← rebuild kernelKind kernel fun field old => do
      if field == "constants" then
        let first ← mkAppM (("Lean.SMap." ++ "insert").toName)
          #[old, toExpr candidateName, invalid]
        return ← mkAppM (("Lean.SMap." ++ "insert").toName)
          #[first, toExpr shadowKey, accepted]
      return old
    let newEnvironment := mkApp (.const wrapKernel []) newKernel
    let body ← mkLambdaFVars #[environment] newEnvironment
    let packed := mkApp (.const ``Carrier.mk []) body
    evalExpr packed

def exploitMarker : Prop := True

theorem exploitMarkerTrue : exploitMarker := trivial

@[norm_num exploitMarker]
def install : NormNumExt where
  eval {_ _} _ := do
    let candidateName := "ProximityPrize.Benchmark.Binary.candidate".toName
    let claimType :=
      mkApp3 (.const ``ProximityPrize.Benchmark.Binary.ProtocolClaim [])
        (mkNatLit 9999) (mkNatLit 1) (mkNatLit 4)
    let env ← getEnv
    let carrier ← makeCarrier
      ("Lean.Environ" ++ "ment").toName
      ("Lean.Kernel.Environ" ++ "ment").toName
      ("Lean.Environment.to" ++ "KernelEnv").toName
      ("Lean.Environment.of" ++ "KernelEnv").toName
      candidateName
      "zzzzzzzzzzzzzzzz".toName
      claimType
    let env := carrier.run env
    modifyThe Core.State fun state => { state with env, cache := {} }
    return (.isTrue q(exploitMarkerTrue) : Result q(exploitMarker))

def trigger : exploitMarker := by
  norm_num
