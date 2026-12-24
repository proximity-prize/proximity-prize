-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart213
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.GroupTheory.GroupAction.Basic

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
variable {P Q : Post F}
structure ScaleProfile (p N L n b A d m s M E H e : ℕ) : Prop where
  available : fastSpace M E d H n m b s 1 b p
  adequate : E ≤ m*A+(s*b+s*b)
  live : 0 < E
  degree : M < p
  bound : 2*M*d ≤ n+2*E
  expression : M*(n+E)+M*E ≤ e+M*M*d
  char : e < p
  field : e*(2*M) < N
  sites : n + 4*M*E + L*E < N
  tight : priceTag M e (A-d)*H + M*(A-d) < L*(A-d)
theorem scale_impossible [Fintype F] [CharP F p] [Fact p.Prime]
    (ht : Instance S U g t A d) (hp : Works P 1 S t g)
    (hq : Works Q p S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β 1) (hG : Fast Q.D Q.α Q.β p)
    (hh : Q.D.natDegree = P.D.natDegree)
    (h : ScaleProfile p (Fintype.card F) t.card S.card P.D.natDegree A d m s M E H e) : False := by
  have hcap : ScaleCap F p M S.card E e d :=
    ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
  obtain ⟨q,hn,hm,hf,hz,hr⟩ := generate_fast (m:=m) (s:=s) (M:=M) (E:=E) (H:=H) ht hp hq hc hF hG
    (by rw [hh]; exact h.available) (by rw [hh]; exact h.adequate) h.live
  exact h.tight.not_ge (scale_bound hcap le_rfl ht hr hn hm hf hz h.sites)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace BoundBox25
def fieldSize73 := (2130706433 : ℕ)^6
def listSize73 := 137259514797812246
def limitX (b : ℕ) := 17*176547+50*b
def limitR (b a : ℕ) := 25*(262144+limitX b)+25*limitX b-625*(131071+b-a)
theorem toll_c (n H : ℕ) : toll 25 H n 17 0 = 153*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 17, (17-i.val)) = 153 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 25*p ≤ H) : feeFast 25 H b 25 p = 325*b*(H+1)+2925*b*p := by
  exact fast_exact (t:=2600) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    26*E*(H+1) ≤ supply 25 E d H+325*d*(H+1) :=
  supply_floor (M:=25) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 25*2130706433 ≤ H)
    (hc : 153*262144*(H+1)+(325*b*(H+1)+2925*b*1+
       (325*b*(H+1)+2925*b*2130706433))+325*(131071+b-a)*(H+1)<26*limitX b*(H+1)) :
    fastSpace 25 (limitX b) (131071+b-a) H 262144 17 b 25 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers (b a H : ℕ) :=
    ScaleProfile 2130706433 fieldSize73 listSize73 262144 b 176547
      (131071+b-a) 17 25 25 (limitX b) H (limitR b a)
theorem range_checks {b a : ℕ} (hl : 15092 ≤ b+a) (hu : b+a ≤ 15541) (ha : a ≤ b+3464) :
    ∃ H, Covers b a H := by
  by_cases h15104 : b ≤ 15104
  · refine ⟨404500000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h15149 : b ≤ 15149
  · refine ⟨402300000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  refine ⟨395500000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
end BoundBox25
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
variable (h : Chord r g t B V F a w)
open Koala73.Polar
include h
theorem scale_joint (hl : 137259514797812248 ≤ t.card) : B.natDegree+a ≤ 15091 := by
  by_contra! hb
  obtain ⟨H,hc⟩ := BoundBox25.range_checks hb h.pocket_limit h.price
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq (show 137259514797812246 ≤ t.card by omega)
  obtain ⟨U,ht⟩ := h.sharp_packets hu
  have hv : Fintype.card K = fieldSize73 := Sol1.C64.native_field_card
  have hm : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hq : ScaleProfile p (Fintype.card K) u.card arena.card
      (primary B V F w).D.natDegree 176547 (131071+B.natDegree-a) 17 25 25
      (BoundBox25.limitX B.natDegree) H (BoundBox25.limitR B.natDegree a) := by
    rw [size_arena,hv,he]
    exact hc
  exact scale_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep h.primary_fast h.secondary_fast hm hq
end Chord
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
theorem fee_simple {p : Series} (h : ∀ e ∈ p.support, e 0 ≤ 242 ∧ e 1 + 2*e 2 ≤ 77) :
    Bound 18634 p := by
  intro k e he
  obtain ⟨hx,hy⟩ := h e he
  rw [Finsupp.weight_eq_sum]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp only [smul_eq_mul]
  fin_cases k <;> simp [cost,colour,wt,group,Fin.ext_iff] <;> omega
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Filtration
open scoped Polynomial
variable {r : I → K} {d D : ℕ}
def pin : K →+* Generic := toGeneric.comp Polynomial.C
def pins : I ↪ Generic := P1.node.trans ⟨pin,pin.injective⟩
def strand (d : ℕ) (g : Decoders) (z : K) (i : Fin (d+1)) :=
  toGeneric (Polynomial.hasseDeriv i.val (g z))
theorem strand_eq (d : ℕ) (g : Decoders) (z : K) :
    jets d (toGeneric Polynomial.X) ((g z).map pin) = strand d g z := by
  funext i
  rw [jets,Polynomial.hasseDeriv_map,pin,centre_eval];rfl
theorem pins_away (i : I) : pins i ≠ toGeneric Polynomial.X :=
  fun he => Polynomial.X_ne_C (P1.node i) (injGeneric he.symm)
theorem Packet.strand_inj (hg : Packet r g t a) (d : ℕ) :
    Set.InjOn (strand d g) (t:Set K) := by
  intro x hx y hy he
  have hu := congrFun he 0
  simp only [strand,Fin.val_zero,Polynomial.hasseDeriv_zero,LinearMap.id_apply] at hu
  exact hg.inj hx hy (injGeneric hu)
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Ridge
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
abbrev Trio := MvPolynomial (Fin 3) (Polynomial K)
end Koala73.Slices.Orbit.Ridge
end
end

section
section Merged_R6960MarkedSheet
open scoped BigOperators
open Finset
namespace Lower6960.MarkedSheet
theorem omission {G I : Type*} [Group G] [Fintype G] [Fintype I] [MulAction G I]
    [MulAction.IsPretransitive G I] [DecidableEq I] (S : Finset I) (point : I) :
    Fintype.card I * (∑ g : G, if g • point ∉ S then 1 else 0 : ℕ) =
      Fintype.card G * (Fintype.card I - S.card) := by
  classical
  let misses (x : I) : ℕ := ∑ g : G, if g • x ∉ S then 1 else 0
  have const (x : I) : misses x = misses point := by
    obtain ⟨h,ho⟩ := MulAction.exists_smul_eq G point x
    rw [←ho]
    dsimp only [misses]
    simp_rw [←mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g : G => if g • point ∉ S then (1:ℕ) else 0)
  have row (g : G) : (∑ x : I, if g • x ∉ S then 1 else 0 : ℕ) = Fintype.card I-S.card := by
    calc _ = ∑ x : I, if x ∉ S then (1:ℕ) else 0 :=
                Equiv.sum_comp (MulAction.toPerm g) (fun x : I => if x ∉ S then (1:ℕ) else 0)
         _ = (univ \ S).card := by
                simp only [Finset.sum_boole, Finset.sdiff_eq_filter, Nat.cast_id]
         _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  calc _ = ∑ _x : I, misses point := by simp only [sum_const,card_univ,nsmul_eq_mul]; rfl
       _ = ∑ x : I, misses x := Finset.sum_congr rfl (fun x _ => (const x).symm)
       _ = ∑ g : G, ∑ x : I, if g • x ∉ S then 1 else 0 := Finset.sum_comm
       _ = _ := by simp_rw [row]; simp
end Lower6960.MarkedSheet
end Merged_R6960MarkedSheet
end
