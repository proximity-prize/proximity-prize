import ProximityPrize.SubmissionLower.Jet4_Low77Nodes

set_option Elab.async false

namespace Koala6977.Low.Primary
open K1_13 (Shape)
open Koala6977.Low.Mark
open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound24k_Alpha
open Koala6978.Jet4.Subcase2bSound24k_V4 Koala6978.Jet4.Subcase2bTables24k

def fastGram (g : Shape) : BAGram :=
  ⟨baFast g ⟨1,0,0⟩ ⟨1,0,0⟩,baFast g ⟨1,0,0⟩ ⟨1,1,0⟩,baFast g ⟨1,0,0⟩ ⟨3,3,1⟩,
   baFast g ⟨1,1,0⟩ ⟨1,1,0⟩,baFast g ⟨1,1,0⟩ ⟨3,3,1⟩,baFast g ⟨3,3,1⟩ ⟨3,3,1⟩⟩

theorem fastGram_eq (g : Shape) : fastGram g=mkBAGram g := by
  simp only [fastGram,mkBAGram,baFast_eq_B_A]

def quickParams (p : Params) : Bool :=
  let s := markBox p
  p.w≤shapeW (paramsBox p) && 1≤p.bl && 1≤p.jl && 1≤p.tl && 1≤p.w &&
    capW8000F p.w == p.mu && decide (baLinWeights (fastGram s) s.b s.j s.t = Alpha.weightTuple p)

def TileNode.quick (roots : RootStore) (n : TileNode) : Bool :=
  match roots.get n.root with
  | none => false
  | some root =>
    let s := n.exBox
    let eb := highBox s
    let ec := 0<shapeW s && 0<s.tl && s.th≤22 && checkExNumNFast (highW s) s.tl (capW8000F (shapeW s)) eb (fastGram eb) n.ex
    let b := markBox n.p
    let alt := checkAlphaAllN24kFast n.p.w (capW8000F n.p.w) b (fastGram b) globalOwnW24k[n.p.w-1]! n.extra
    quickParams n.p && insideBox (paramsBox n.p) (tileBox root) &&
      (root.ex_num≤n.ex || (insideBox (paramsBox n.p) s && ec)) &&
      (root.alpha_N==n.a || (n.p.w≤554 && alt && mergeOK root.alpha_N n.extra n.a))

theorem quick_eq (roots : RootStore) (n : TileNode) : n.quick roots=n.ok roots := by
  cases h : roots.get n.root <;> simp only [h,TileNode.quick,TileNode.ok,quickParams,paramsOK,excessOK,alternate,Alpha.weightActual,
    fastGram_eq,capW8000F_eq]
  all_goals first | rfl | (congr 8 <;> simp)

theorem list_ok_of_quick {roots : RootStore} {ns : List TileNode} (h : ns.all (TileNode.quick roots)=true) :
    ns.all (TileNode.ok roots)=true := by
  apply List.all_eq_true.mpr
  intro x hx
  rw [←quick_eq]
  exact List.all_eq_true.mp h x hx

end Koala6977.Low.Primary
