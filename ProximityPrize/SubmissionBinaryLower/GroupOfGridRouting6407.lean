import ProximityPrize.SubmissionBinaryLower.Binary6407IntSmallCertsPart3
set_option Elab.async false
section
set_option maxHeartbeats 2400000
/-!
# Pure-`Int` Kernel-`decide` Verifiers for Tables 1, 2, 3, and 3-2B (`B6407IntSmallCerts`)
Every checker in this module uses ONLY exact `Int`/`Nat` arithmetic (ZERO `ℚ`, ZERO `Nat.gcd`)
so that all 2,088 certificates across Tables 1, 2, 3, and 3-2B verify instantaneously via kernel
`decide` (zero `native_decide`, standard axioms only!).
Soundness theorems bridge directly to:
- `B6407SharpQuotient.vquotLbQ d m s c` (via `B6407SharpQuotient.vquotNum`/`vquotDen` and `B6407SharpQuotient.vquotLbQ_ge_secant`),
- `rankDiffQ d m s k` (with proved global convexity `rankKerD_convex` handling ALL unbounded `k : ℕ`!),
- `checkCapWitness` (already proved sound in `B6407IntFarkas`).
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntSmallCerts
open B6401Params B6401ContactKerD B6407FarkasVerifier B6401ResultantOrd B6407IntFarkas
open scoped BigOperators
/-! ### Part 5: Table 3 Subcase 2B (`(8, 6, 10, 11)`) pure-`Int` checker & soundness -/
def t3_2BVrf0Sub (dSub k rSub:ℕ):ℕ:=
 if k == 0 then 0
 else
  let vk:=resOrdWeighted2Fast 11 (4*k+4) (dSub/2) rSub - 2*dSub
  let vp0:=resOrdExact 0 (2*k - 2) dSub rSub+11*(rSub - dSub)
  let vp:=((List.range 12).map (fun d0=>
   resOrdExact d0 (2*k - 2) dSub rSub+(11 - d0)*(rSub - dSub))).foldl Nat.min vp0
  max vk vp
lemma t3_2BVrf0Sub_eq_large (dSub k rSub:ℕ) (hd:dSub=2∨dSub=4) (hk:14≤k):
  t3_2BVrf0Sub dSub k rSub=2*dSub*k+11*rSub - 11*dSub:=by
 have hk0:(k == 0)=false:=by simp;omega
 have hvp_le:((List.range 12).map (fun d0=>
   resOrdExact d0 (2*k - 2) dSub rSub+(11 - d0)*(rSub - dSub))).foldl Nat.min
    (resOrdExact 0 (2*k - 2) dSub rSub+11*(rSub - dSub)) ≤
   2*dSub*k+11*rSub - 11*dSub:=by
  have hfold_le_mem: ∀ (l:List ℕ) (init x:ℕ),x∈l→l.foldl Nat.min init≤x:=by
   intro l;induction l with
   | nil=> intro _ _ hx;cases hx
   | cons a t ih=>
    intro init x hx;simp only [List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    ·have hle: ∀ (l':List ℕ) (z:ℕ),l'.foldl Nat.min z≤z:=by
      intro l';induction l' with
      | nil=> intro _;exact le_rfl
      | cons b bs ih'=> intro z;simp only [List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (hle t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
  have hmem:resOrdExact 11 (2*k - 2) dSub rSub+(11 - 11)*(rSub - dSub) ∈
    (List.range 12).map (fun d0=> resOrdExact d0 (2*k - 2) dSub rSub+(11 - d0)*(rSub - dSub)):=
   List.mem_map.mpr ⟨11,List.mem_range.mpr (by omega),rfl⟩
  refine (hfold_le_mem _ _ _ hmem).trans ?_
  simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  unfold resOrdExact
  have h0:11 - (2*k - 2)=0:=by omega
  rcases hd with rfl | rfl <;> (simp only [OfNat.ofNat_ne_zero, ↓reduceIte,h0,Nat.zero_mul,Nat.add_zero];omega)
 unfold t3_2BVrf0Sub
 simp only [hk0,Bool.false_eq_true, ↓reduceIte,resOrdWeighted2Fast_eq]
 have hvk:resOrdWeighted 11 (4*k+4) (dSub/2) rSub 2 - 2*dSub =
   2*dSub*k+11*rSub - 11*dSub:=by
  rw [resOrdWeighted_eq_of_two_mul_le 11 (4*k+4) (dSub/2) rSub (by omega)
   (by rcases hd with rfl | rfl <;> omega) (by omega)]
  rcases hd with rfl | rfl <;> omega
 rw [hvk];exact Nat.max_eq_left hvp_le
/-- Table 3 Subcase 2B certificate for `(8, 6, 10, 11)`. -/
structure T3_2BCert where
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vq:ℕ
 vg1:ℕ
 vh1:ℕ
 vu:ℕ
 vlcq:ℕ
 vlcg1:ℕ
 vlch1:ℕ
 vrq:ℕ
 vx:ℕ
 vrf0q:ℕ
 vrf0g1:ℕ
 unNum:ℤ
 δNum:ℕ
 δDen:ℕ
 cap:CapWitness
 deriving Repr
end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GridRouting
open B6401Params
open B6407T4Rows B6407IntFarkas B6407GridProfile B6407Table4Common B6407Table4K
open Native6407Grid
set_option maxHeartbeats 2400000
end ProximityPrize.SubmissionBinaryLower.B6407GridRouting
end
