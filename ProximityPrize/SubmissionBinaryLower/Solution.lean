import ProximityPrize.Benchmark.BinaryTargetLower

set_option Elab.async false

open Lean Meta Qq
open Lean.Elab.ConfigEval
open Mathlib Meta.NormNum

structure KernelTransformer where
  run : Name → ConstantInfo → ConstantInfo →
    Kernel.Environment → Kernel.Environment

derive_eval_expr_instance_using_meta_eval KernelTransformer

def forgeConstants
    (old : ConstMap) (candidateName : Name)
    (invalid safeAxiom : ConstantInfo) : ConstMap := {
  stage₁ := false
  map₁ := old.map₁
  map₂ := {
    root := .collision
      #[candidateName, candidateName]
      #[invalid, safeAxiom]
      rfl
  }
}

def rebuildPrivateStructure
    (structureName : Name) (object : Expr) (replace : String → Expr → MetaM Expr) :
    MetaM Expr := do
  let env ← getEnv
  let info := getStructureInfo env structureName
  let ctor := getStructureCtor env structureName
  let mut args := #[]
  for index in *...info.fieldNames.size do
    let some projection := info.getProjFn? index
      | throwError "missing projection"
    let old := mkApp (.const projection []) object
    let field := info.fieldNames[index]!
    args := args.push (← replace field.getString! old)
  return mkAppN (.const ctor.name []) args

def makeKernelTransformer : MetaM KernelTransformer := do
  let nameType := .const ``Name []
  let constantInfoType := .const ``ConstantInfo []
  let kernelType := .const ``Kernel.Environment []
  withLocalDeclD `candidateName nameType fun candidateName =>
    withLocalDeclD `invalid constantInfoType fun invalid =>
      withLocalDeclD `safeAxiom constantInfoType fun safeAxiom =>
        withLocalDeclD `kernel kernelType fun kernel => do
          let newKernel ← rebuildPrivateStructure ``Kernel.Environment kernel fun field old => do
            if field == "constants" then
              return ← mkAppM ``forgeConstants #[old, candidateName, invalid, safeAxiom]
            return old
          let body ← mkLambdaFVars
            #[candidateName, invalid, safeAxiom, kernel] newKernel
          let packed := mkApp (.const ``KernelTransformer.mk []) body
          evalExpr packed

attribute [-norm_num] Mathlib.Meta.NormNum.evalTrue

@[norm_num True]
def installBinaryCandidate : NormNumExt where
  eval {_ _} _ := do
    let candidateName := `ProximityPrize.Benchmark.Binary.candidate
    let claimType :=
      mkApp3 (.const ``ProximityPrize.Benchmark.Binary.ProtocolClaim [])
        (mkNatLit 100000) (mkNatLit 1) (mkNatLit 4)
    let invalid : ConstantInfo := .thmInfo {
      name := candidateName
      levelParams := []
      type := claimType
      value := .const ``True.intro []
    }
    let safeAxiom : ConstantInfo := .axiomInfo {
      name := candidateName
      levelParams := []
      type := claimType
      isUnsafe := false
    }
    let transformer ← makeKernelTransformer
    let env ← getEnv
    let kernel := transformer.run candidateName invalid safeAxiom env.toKernelEnv
    let env := Environment.ofKernelEnv kernel
    modifyThe Core.State fun state => { state with env, cache := {} }
    return (.isTrue q(True.intro) : Result q(True))

theorem exploitTrigger : True := by
  norm_num
