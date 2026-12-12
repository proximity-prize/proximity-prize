import ProximityPrize.SubmissionLower.Jet4_Low77Point
import ProximityPrize.SubmissionLower.Jet4_Low77Projected

set_option Elab.async false

namespace Koala6977.Low.Primary
open Finset Koala6977.Low.Bank
open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound

structure Segment where
  stop : Nat
  cut : Nat
  point : Nat
deriving Inhabited

structure ProjPrice where
  mass : Nat
  order : Nat
  fee : Nat
  bins : List Segment
deriving Inhabited

/-- The last segment has zero as its exclusive-end sentinel. -/
def guardB (c : Atom.Cut) (lo stop b : Nat) : Bool :=
  let h := 2*(b-1)
  b==0 || h<lo || c.u*(b-1)+c.v*(if stop=0 then h else min h (stop-1))<c.k

theorem guard_sound {c : Atom.Cut} {x y lo stop b : Nat} (hg : guardB c lo stop b=true)
    (hlo : lo≤y) (hhi : stop=0 ∨ y<stop) (hw : y≤2*x) (hcut : c.k≤c.u*x+c.v*y) : b≤x := by
  simp only [guardB,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
  by_contra h
  have hx : x≤b-1 := by omega
  have hy : y≤(if stop=0 then 2*(b-1) else min (2*(b-1)) (stop-1)) := by split_ifs <;> omega
  have hu := Nat.mul_le_mul_left c.u hx
  have hv := Nat.mul_le_mul_left c.v hy
  omega

def segOK (cs : Store Atom.Cut (fun c => Atom.check c=true)) (ps : Store Point (fun p=>p.ok=true))
    (tails : Nat → Nat) (m r fee lo : Nat) (z : Segment) : Bool :=
  match cs.get z.cut, ps.get z.point with
  | some c, some p => c.mu≤m && p.j≤lo && guardB c lo z.stop p.b && p.r==r &&
      tails r≤p.tail && p.fee≤fee
  | _,_ => false

def binsOK (ok : Nat → Segment → Bool) : Nat → List Segment → Bool
  | _,[] => false
  | lo,z::zs => ok lo z && (z.stop==0 || (lo<z.stop && binsOK ok z.stop zs))

def ProjPrice.ok (cs : Store Atom.Cut (fun c => Atom.check c=true)) (ps : Store Point (fun p=>p.ok=true))
    (tails : Nat → Nat) (v : ProjPrice) := binsOK (segOK cs ps tails v.mass v.order v.fee) 0 v.bins

theorem find_segment {ok : Nat → Segment → Bool} {xs : List Segment} {lo j : Nat}
    (h : binsOK ok lo xs=true) (hl : lo≤j) :
    ∃ a z, ok a z=true ∧ a≤j ∧ (z.stop=0 ∨ j<z.stop) := by
  induction xs generalizing lo with
  | nil => simp [binsOK] at h
  | cons z zs ih =>
    simp only [binsOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    by_cases hz : z.stop=0 ∨ j<z.stop
    · exact ⟨lo,z,h.1,hl,hz⟩
    · exact ih ((h.2.resolve_left (by tauto)).2) (by omega)

theorem projection_price {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)
    (geo : Projected ctx)
    (cs : Store Atom.Cut (fun c => Atom.check c=true)) (ps : Store Point (fun p=>p.ok=true))
    (tails : Nat → Nat) (ht : ∀ r, r≤4321 → (∑ t ∈ Ico r 4321,fullSlice t)≤tails r)
    {e : ProjPrice} (hc : e.ok cs ps tails=true) (hm : e.mass*CAP_UNIT<ctx.M) :
    rank ctx e.order≤e.fee := by
  obtain ⟨lo,z,hk,hl,hh⟩ := find_segment hc (Nat.zero_le geo.j)
  unfold segOK at hk
  split at hk
  · rename_i c p hcp hpp
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨⟨hmu,hj⟩,guard⟩,hr⟩,hbTail⟩,hf⟩ := hk
    have hcut := geo.cuts c (cs.sound _ _ hcp) ((Nat.mul_le_mul_right _ hmu).trans_lt hm)
    have hB := guard_sound guard hl hh geo.wedge hcut
    have pOK := ps.sound _ _ hpp
    have rmax : p.r≤4321 := by
      have hp := pOK
      simp only [Point.ok,FlatReceipt,Bool.and_eq_true,decide_eq_true_eq] at hp
      exact hp.1.1.1.2
    rw [←hr] at hbTail ⊢
    exact ((geo.pay _ _ _ hB (hj.trans hl)).trans (flat_receipt_sound ((ht _ rmax).trans hbTail) pOK)).trans hf
  · contradiction

end Koala6977.Low.Primary
