import ProximityPrize.SubmissionLower.Jet4_Low77OrderSum
import ProximityPrize.SubmissionLower.Jet4_Low77Source

set_option Elab.async false

namespace Koala6977.Low.Primary
open Finset MvPolynomial Koala6977.Low.Cover
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase
open Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000)

structure Line where
  stop : Nat
  fee : Nat
  key : Nat
deriving Inhabited

def Line.step (x : Line) : OrderSum.Step := ⟨x.stop,x.fee⟩

def lineOK (store : Store Ticket Sem) (b : Bounds) (r : Nat) (l : Line) : Bool :=
  match store.get l.key with
  | none => false
  | some x => insideBox b x.box && x.minW≤shapeW b && x.mass≤capW8000 (shapeW b) &&
      x.order≤r && x.fee≤l.fee

structure Leaf where
  tag : Nat
  lines : List Line

def Leaf.ok (store : Store Ticket Sem) (l : Leaf) : Bool :=
  OrderSum.check Line.step (lineOK store (leafBounds l.tag)) maxOrder24000 3 l.lines &&
    OrderSum.bill 3 (l.lines.map Line.step)<693775653471356072

theorem leaf_sound {k ι : Type} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (bent : Bent ctx) (mass : capW8000 ctx.CW*CAP_UNIT<ctx.M) (g : Projected ctx)
    {s : Store Ticket Sem} {v : Leaf} (hc : v.ok s = true) (hf : FitsG ctx (leafBounds v.tag)) :
    (∑ r ∈ Ico 3 maxOrder24000,rank ctx r) < 693775653471356072 := by
  have mono : Antitone (rank ctx) := Kill.space_anti ctx.T ctx.P ctx.hP
  have ok (r : Nat) (l : Line) (h : lineOK s (leafBounds v.tag) r l=true) : rank ctx r≤l.step.price := by
    unfold lineOK at h
    split at h
    · contradiction
    · rename_i x hx
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨fit,wm⟩,mm⟩,ord⟩,fee⟩ := h
      have w := shapeW_le hf
      have mh := (Nat.mul_le_mul_right CAP_UNIT (mm.trans (capW8000_mono w))).trans_lt mass
      exact ((mono ord).trans (s.sound _ _ hx ctx bent mass g (fits_larger fit hf) (wm.trans w) mh)).trans fee
  simp only [Leaf.ok,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (OrderSum.bill_bound mono (OrderSum.check_sound ok hc.1)).trans_lt hc.2

end Koala6977.Low.Primary
