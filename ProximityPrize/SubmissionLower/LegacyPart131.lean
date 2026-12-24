-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart130

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem multiple {F : Form} (hi : i ∈ zeros u f z) (hd : depth (height 1) 12 F) :
    van i^12 ∣ place u f z i F := by
  obtain ⟨hy,hw⟩ := at_hit hi
  rw [F.as_sum,map_sum]
  apply dvd_sum
  intro e he
  have hb := hd e he
  rw [ht,one_mul] at hb
  refine (pow_dvd_pow (van i) hb).trans ?_
  rw [pow_add,pow_add,term]
  simp only [place,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
  exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hy _) (pow_dvd_pow_of_dvd hw _)) _) _)) _
theorem repeated (hi : i ∈ zeros u f z) (hl : run f z L = 0) (ht : repeats u L F) :
    van i^12 ∣ run f z F := by
  obtain ⟨G,hg⟩ := ht i
  have hh := multiple hi hg
  rw [map_sub,map_mul,place_center,place_center,hl,zero_mul,sub_zero] at hh
  exact hh
theorem run_degree (hf : (f z).natDegree ≤ 131071) (hs : F ∈ Source r) :
    (run f z F).natDegree < tally := by
  rw [F.as_sum,map_sum]
  apply lt_of_le_of_lt _ (show tally-1 < tally by decide +kernel)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact (run_term _ _ hf).trans (Nat.le_sub_one_of_lt (((mem_restrictSupport_iff K).mp hs he).1))
theorem run_zero (h : Marked u f s P Q R) (hf : F ∈ Source r)
    (hm : repeats u (row P Q R) F) (z : K) (hz : z ∈ s) : run f z F = 0 := by
  apply zero_by_contacts (m:=12) P1.node (zeros u f z)
  · intro i hi;exact repeated hi (run_row h hz) hm
  · exact (run_degree (Soft.poly_bound h.family z hz) hf).trans_le
      (Nat.mul_le_mul_left 12 (h.family.mass z hz))
theorem fine_width (h : Marked u f s P Q R) : widthPair P Q ≤ 21100 := by
  by_contra! hn
  obtain ⟨F,hf,hne,hm⟩ := interpolate h hn
  exact impossible h hn hne hf (run_zero h hf hm)
end Koala73.Slices.Cut.Further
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem value_X0 (z : K) : value z (MvPolynomial.X 0) = Polynomial.X := by
  rw [value_apply,layers,finSuccEquiv_X_zero,Polynomial.map_X]
theorem swapQ (h : degreeOf 2 Q = 0) (z c : K) : value z (pin 1 c Q) = value c Q := by
  rw [Q.as_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl ?_
  intro e he
  have h₂ : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ he).trans_eq h)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  have hx : value c (MvPolynomial.X 1) = Polynomial.C c := value_X c 0
  simp [Fin.prod_univ_succ,h₂,hx,value_X0,value_C]
def mix (R : Form3) (c z : K) := value z (pin 1 c R)
theorem mix_self (R : Form3) (z : K) : mix R z z = value z R := specialized 0 z R
theorem mix_site (h : Marked u f s P Q R) (hi : defect u P Q R i = 0) (c z : K) :
    Polynomial.eval (P1.node i) (mix R c z) =
      Polynomial.eval (P1.node i) (value z P) * (u 0 i + c*u 1 i) +
      Polynomial.eval (P1.node i) (value c Q) * (u 0 i + z*u 1 i)^p := by
  have he := congrArg (point z) (congrArg (pin 0 c) hi)
  have hx : point z (pin 0 c (feed u i)) = u 0 i + c*u 1 i := by simp [point,feed]
  have hy : point z (pin 0 c (feed' u i)) = (u 0 i+z*u 1 i)^p := by
    change _ = σ (u 0 i+z*u 1 i)
    simp [point,feed']
  simp only [defect,map_sub,map_add,map_mul,map_zero,hx,hy,←commute] at he
  rw [show (0:Fin 2).succ = 1 from rfl,pin_fixed (affine h).1] at he
  rw [mix,eval_value,eval_value]
  have hQ := congrArg (Polynomial.eval (P1.node i)) (swapQ (affine h).2.2.2.1 z c)
  rw [eval_value] at hQ
  rw [hQ] at he
  exact (sub_eq_zero.mp he).symm
def skew (Q R : Form3) (z c w : K) :=
  value z Q * mix R c w - value c Q * mix R z w
theorem swap_cancel (a b c d e f : E) : a*(b*c+d*e)-d*(b*f+a*e) = b*(a*c-d*f) := by
  ring
theorem skew_site (h : Marked u f s P Q R) (hi : i ∈ active u f s) (z c w : K) :
    Polynomial.eval (P1.node i) (skew Q R z c w) =
      Polynomial.eval (P1.node i) (value w P) *
        (Polynomial.eval (P1.node i) (value z Q) * (u 0 i + c*u 1 i) -
         Polynomial.eval (P1.node i) (value c Q) * (u 0 i + z*u 1 i)) := by
  obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp (show i ∈ s.biUnion (zeros u f) from hi)
  have he := h.marked t ht i ht'
  rw [skew,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
     mix_site h he,mix_site h he]
  exact swap_cancel _ _ _ _ _ _
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem active_large (h : Marked u f s P Q R) : 237781 ≤ (active u f s).card := by
  by_contra! hn
  have hl := (spread_of_family h.family).at237780 s (Subset.refl _) (Nat.zero_le _) (by omega)
  exact (by decide : ¬133021931750570104 ≤ 120755205555423613) (h.large.trans hl)
theorem cross_cap (h : Marked u f s P Q R) (z c w y : K) :
    (value y P * skew Q R z c w).natDegree ≤ 199282 := by
  have hw := Cut.small_width h
  have ha (t : K) : (value t P).natDegree ≤ 22737 :=
    (value_degree _ _).trans ((le_max_left ..).trans hw)
  have hb (t : K) : (value t Q).natDegree ≤ 22737 :=
    (value_degree _ _).trans ((le_max_right ..).trans hw)
  have hc (t : K) : (mix R t w).natDegree ≤ 131071+22737 :=
    (value_degree _ _).trans ((pin_mono ..).trans (h.height.trans (Nat.add_le_add_left hw _)))
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ha y)
    ((Polynomial.natDegree_sub_le ..).trans
      (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hb z) (hc c)))
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hb c) (hc z))))))
theorem cross (h : Marked u f s P Q R) (z c w y : K) :
    value y P * skew Q R z c w = value w P * skew Q R z c y := by
  by_contra hn
  have hd := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (cross_cap h z c w y) (cross_cap h z c y w))
  have hx : (active u f s).card ≤ 199282 := by
    refine le_trans ?_ hd
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr hn) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,skew_site h hi,
      skew_site h hi,sub_eq_zero,mul_left_comm]
  exact (by decide : ¬237781 ≤ 199282) ((active_large h).trans hx)
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem numerator (h : Marked u f s P Q R) (hz : z ∈ s) (c : K) :
    value z Q * num f Q R z c =
      skew Q R z c z + value z P * (value c Q * f z) := by
  rw [num,swapQ (affine h).2.2.2.1,skew,mix_self,←h.law z hz,mix]
  ring
theorem exchange (h : Marked u f s P Q R) (hz : z ∈ s) (c w : K) :
    value z Q * (value w P * num f Q R z c) =
      value z P * (skew Q R z c w + value w P * (value c Q * f z)) := by
  rw [mul_left_comm,numerator h hz,mul_add,cross h,mul_left_comm (value w P) (value z P),
    ←mul_add]
theorem divide (h : Marked u f s P Q R) (hz : z ∈ s) (hc : Clear P Q z) (c w : K) :
    value z P ∣ value w P * num f Q R z c :=
  hc.rel.dvd_of_dvd_mul_left ⟨_,exchange h hz c w⟩
variable {L M U : Polynomial K}
theorem reweight (hl : L ≠ 0)
    (h₀ : ∀ i : I, Polynomial.eval (P1.node i) L ≠ 0)
    (w : I → K) (hd : U.natDegree ≤ 131071 + L.natDegree)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) U = Polynomial.eval (P1.node i) L * w i)
    (hh : L ∣ M * U) :
    ∃ V : Polynomial K, V.natDegree ≤ 131071 + M.natDegree ∧
      (∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) V = Polynomial.eval (P1.node i) M * w i) ∧
      M * U = L * V := by
  obtain ⟨V,hv⟩ := hh
  refine ⟨V,?_,?_,hv⟩
  · by_cases hn : V = 0
    · simp [hn]
    have hh' : (L*V).natDegree ≤ M.natDegree + (131071+L.natDegree) := by
      rw [←hv]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left hd _)
    rw [Polynomial.natDegree_mul hl hn] at hh'
    omega
  intro i hi
  apply mul_left_cancel₀ (h₀ i)
  rw [←Polynomial.eval_mul,←hv,Polynomial.eval_mul,he i hi,mul_left_comm]
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def NoSites (L : Polynomial K) : Prop := ∀ i : I, Polynomial.eval (P1.node i) L ≠ 0
theorem common_denom (h : Marked u f s P Q R) (hz : z ∈ s) (hc : Clear P Q z)
    {M : Polynomial K} (hd : ∀ c, value z P ∣ M * num f Q R z c) :
    Nonempty (Lift u f z M) := by
  have hn : NoSites (value z P) := fun i => (hc.nonvanishing i).1
  let W := lift h hz hc.left
  have hv : value z P ∣ M * W.V := by
    change _ ∣ M * (num f Q R z 1 - num f Q R z 0)
    rw [mul_sub]
    exact dvd_sub (hd 1) (hd 0)
  obtain ⟨U,hu,hu',_⟩ := reweight hc.left.1 hn (u 0) W.left W.x (hd 0)
  obtain ⟨V,hv,hv',_⟩ := reweight hc.left.1 hn (u 1) W.right W.y hv
  exact ⟨⟨U,V,hu,hv,hu',hv'⟩⟩
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {L : Polynomial K} {w : K}
def Lift.read (W : Lift u f z L) (c : K) := W.U + Polynomial.C c * W.V
theorem Lift.cap (W : Lift u f z L) (c : K) :
    (W.read c).natDegree ≤ 131071 + L.natDegree :=
  (Polynomial.natDegree_add_le ..).trans (max_le W.left
    ((Polynomial.natDegree_C_mul_le ..).trans W.right))
theorem Lift.at_hit (W : Lift u f z L) (hi : i ∈ zeros u f z) (c : K) :
    Polynomial.eval (P1.node i) (W.read c) =
      Polynomial.eval (P1.node i) L * (u 0 i + c*u 1 i) := by
  rw [Lift.read,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,W.x i hi,W.y i hi,
    mul_left_comm c,mul_add]
theorem hit_ident (h : Family u f s) (hz : z ∈ s) {F G : Polynomial K}
    (hf : F.natDegree ≤ 176546) (hg : G.natDegree ≤ 176546)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) F = Polynomial.eval (P1.node i) G) :
    F = G := by
  by_contra hn
  have hx : (zeros u f z).card ≤ (F-G).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hn)
      P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,he i hi,sub_self]
  exact (by decide : ¬176547 ≤ 176546)
    ((h.mass z hz).trans (hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le hf hg))))
theorem Lift.self (W : Lift u f z L) (h : Family u f s) (hz : z ∈ s)
    (hd : L.natDegree ≤ 22737) : W.read z = L * f z := by
  apply hit_ident h hz ((W.cap z).trans ((Nat.add_le_add_left hd 131071).trans (by decide)))
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hd (Soft.poly_bound h z hz)).trans
      (by decide)))
  intro i hi
  have hf : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  rw [W.at_hit hi,Polynomial.eval_mul,hf]
theorem Lift.distinct (W : Lift u f z L) (B : Lift u f w L) (h : Family u f s)
    (hz : z ∈ s) (hw : w ∈ s) (hl : L ≠ 0) (hn : NoSites L)
    (hd : L.natDegree ≤ 22737) (hu : W.U = B.U) (hv : W.V = B.V) : z = w := by
  by_contra he
  have ha := W.self h hz hd
  have hb := B.self h hw hd
  rw [Lift.read,←hu,←hv] at hb
  rw [Lift.read] at ha
  have dv : L ∣ W.V := by
    have hh : L ∣ Polynomial.C (z-w)*W.V := by
      rw [map_sub,sub_mul,←add_sub_add_left_eq_sub _ _ W.U,ha,hb,←mul_sub]
      exact dvd_mul_right _ _
    have hc := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map Polynomial.C
    obtain ⟨d,hc'⟩ := (hc.dvd : Polynomial.C (z-w) ∣ 1)
    have hv' := dvd_mul_of_dvd_left hh d
    rwa [mul_right_comm,←hc',one_mul] at hv'
  have du : L ∣ W.U := by
    rw [←add_sub_cancel_right W.U (Polynomial.C z * W.V),ha]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right dv _)
  exact W.bad h hz hl (fun i _ => hn i) du dv
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K}
theorem smallP (h : Marked u f s P Q R) (c : K) : (value c P).natDegree ≤ 22737 :=
  (value_degree _ _).trans ((le_max_left ..).trans (Cut.small_width h))
theorem smallQ (h : Marked u f s P Q R) (c : K) : (value c Q).natDegree ≤ 22737 :=
  (value_degree _ _).trans ((le_max_right ..).trans (Cut.small_width h))
theorem skew_bound (h : Marked u f s P Q R) (c d w : K) :
    (skew Q R c d w).natDegree ≤ 176546 := by
  have hm (b : K) : (mix R b w).natDegree ≤ 131071+22737 :=
    (value_degree _ _).trans ((pin_mono ..).trans (h.height.trans
      (Nat.add_le_add_left (Cut.small_width h) _)))
  exact (Polynomial.natDegree_sub_le ..).trans
    ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h c) (hm d)))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h d) (hm c)))).trans (by decide))
theorem Lift.skew_id (W : Lift u f z (value w P)) (h : Marked u f s P Q R)
    (hz : z ∈ s) (c d : K) :
    value c Q * W.read d - value d Q * W.read c = skew Q R c d w := by
  have hd (b : K) := (W.cap b).trans (Nat.add_le_add_left (smallP h w) _)
  apply hit_ident h.family hz ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h c) (hd d)))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h d) (hd c)))).trans
      (by decide))) (skew_bound h c d w)
  intro i hi
  have ha : i ∈ active u f s := mem_biUnion.mpr ⟨z,hz,hi⟩
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,W.at_hit hi,W.at_hit hi,
    skew_site h ha,mul_sub,mul_left_comm (Polynomial.eval _ (value c Q)),
    mul_left_comm (Polynomial.eval _ (value d Q))]
theorem Lift.inject (W : Lift u f z (value w P)) (B : Lift u f y (value w P))
    (h : Marked u f s P Q R) (hw : Clear P Q w) (hz : z ∈ s) (hy : y ∈ s)
    (hc : value c Q ≠ 0) (he : W.read c = B.read c) : z = y := by
  have ht (d : K) : W.read d = B.read d := by
    apply mul_left_cancel₀ hc
    have hh := (W.skew_id h hz c d).trans (B.skew_id h hy c d).symm
    rw [he] at hh
    exact sub_left_inj.mp hh
  have ha : W.U = B.U := by simpa [Lift.read] using ht 0
  have hb : W.V = B.V := by simpa [Lift.read,ha] using ht 1
  exact W.distinct B h.family hz hy hw.left.1 (fun i => (hw.nonvanishing i).1)
    (smallP h w) ha hb
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem mix_flip (R : Form3) (z w : K) : mix R z w = value z (pin 2 (σ w) R) := by
  suffices hh : (value w).comp (pin 1 z) = (value z).comp (pin 2 (σ w)) by
    exact DFunLike.congr_fun hh R
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [value_C]
  intro j
  have h₁ : value z (MvPolynomial.X 1) = Polynomial.C z := value_X z 0
  have h₂ : value w (MvPolynomial.X 2) = Polynomial.C (σ w) := value_X w 1
  fin_cases j <;> simp [h₁,h₂,value_C,value_X0]
def other (f : Decoders) (P R : Form3) (z w : K) := mix R z w - value w P * f z
theorem other_hit (h : Marked u f s P Q R) (hz : z ∈ s) (hi : i ∈ zeros u f z) (w : K) :
    Polynomial.eval (P1.node i) (other f P R z w) =
      Polynomial.eval (P1.node i) (value z Q) * (u 0 i + w * u 1 i)^p := by
  have he : defect u P Q R i = 0 := h.marked z hz i hi
  have hf : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  rw [other,Polynomial.eval_sub,Polynomial.eval_mul,mix_site h he,hf,add_sub_cancel_left]
theorem other_cap (h : Marked u f s P Q R) (hz : z ∈ s) (w : K) :
    (other f P R z w).natDegree ≤ 131071+22737 := by
  have hm : (mix R z w).natDegree ≤ 131071+22737 :=
    (value_degree _ _).trans ((pin_mono ..).trans (h.height.trans
      (Nat.add_le_add_left (Cut.small_width h) _)))
  apply (Polynomial.natDegree_sub_le ..).trans (max_le hm ?_)
  rw [add_comm]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallP h w)
    (Soft.poly_bound h.family z hz))
theorem eval_turn (i : I) (T : Polynomial K) : Polynomial.eval (P1.node i) (turn T) =
    σ (Polynomial.eval (P1.node i) T) := Soft.Twist.conjugate i T
theorem bridge (h : Marked u f s P Q R) (hz : z ∈ s) (w : K) :
    turn (value z P) * other f P R z w = value z Q * turn (num f Q R z w) := by
  have hn := (num_degree h hz w).trans (Nat.add_le_add_left
    ((le_max_left ..).trans (Cut.small_width h)) 131071)
  apply hit_ident h.family hz
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
      ((turn_degree _).le.trans (smallP h z)) (other_cap h hz w)).trans (by decide)))
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (smallQ h z)
      ((turn_degree _).le.trans hn)).trans (by decide)))
  intro i hi
  rw [Polynomial.eval_mul,Polynomial.eval_mul,eval_turn,eval_turn,other_hit h hz hi,
    num_hit h hz hi,map_mul,mul_left_comm]
  rfl
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def tax (P Q R : Form3) (z w : K) :=
  turn (value z P) * mix R z w - value z Q * turn (mix R w z)
theorem tax_id (h : Marked u f s P Q R) (hz : z ∈ s) (w : K) :
    tax P Q R z w = turn (value z P) * (value w P * f z) -
      value z Q * (turn (value w Q) * turn (primeMap f z)) := by
  have hh := bridge h hz w
  rw [other,num,swapQ (affine h).2.2.2.1,map_sub,map_mul,mul_sub,mul_sub] at hh
  rw [tax,mix,mix]
  rw [mix] at hh
  linear_combination hh
theorem priceP (h : Marked u f s P Q R) (t : Finset K) :
    Cost t 3 (funOf P) := by
  obtain ⟨ha,hb,_⟩ := affine h
  exact priced t _ (by omega)
theorem priceQ (h : Marked u f s P Q R) (t : Finset K) :
    Cost t 3 (funOf Q) := by
  obtain ⟨_,_,ha,hb,_⟩ := affine h
  exact priced t _ (by omega)
theorem price_tax (h : Marked u f s P Q R) (t : Finset K) (w : K) :
    Cost t 7 (fun z => tax P Q R z w) := by
  have hr := (affine h).2.2.2.2
  have hc : Cost t 4 (fun z => mix R z w) := by
    have ha := pin_mono 2 (σ w) R 1
    have hb := pin_mono 2 (σ w) R 2
    exact (priced t (pin 2 (σ w) R) (a:=4) (by omega)).congr (fun z _ => (mix_flip ..).symm)
  have hd : Cost t 4 (fun z => mix R w z) := by
    have ha := pin_mono 1 w R 1
    have hb := pin_mono 1 w R 2
    exact priced t (pin 1 w R) (by omega)
  exact ((priceP h t).turn.mul hc).sub ((priceQ h t).mul hd.turn)
def discrepancy (P Q : Form3) (w y : K) :=
  value w P * turn (value y Q) - value y P * turn (value w Q)
theorem fee (h : Marked u f s P Q R) (hz : z ∈ s) (w y : K) :
    tax P Q R z w * turn (value y Q) - tax P Q R z y * turn (value w Q) =
      (turn (value z P) * discrepancy P Q w y) * f z := by
  rw [tax_id h hz,tax_id h hz,discrepancy]
  ring
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem aligned (h : Marked u f s P Q R) (w y : K) :
    value w P * turn (value y Q) = value y P * turn (value w Q) := by
  by_contra hn
  have he : discrepancy P Q w y ≠ 0 := sub_ne_zero.mpr hn
  obtain ⟨t,ht,hh,hc⟩ := clean h
  let G : Decoders := fun z => turn (value z P) * discrepancy P Q w y
  have hg : ∀ z ∈ t, G z ≠ 0 := fun z hz =>
    mul_ne_zero (Polynomial.map_ne_zero (hc z hz).left.1) he
  have h₁ : Cost t 6 G := (priceP h t).turn.mul (Cost.const (a:=3) _)
  have h₂ : Cost t 7 (fun z => G z * f z) := by
    have ha := (price_tax h t w).mul (Cost.const (a:=0) (turn (value y Q)))
    have hb := (price_tax h t y).mul (Cost.const (a:=0) (turn (value w Q)))
    exact (ha.sub hb).congr (fun z hz => fee h (ht hz) w y)
  exact (show ¬117915795889157236 ≤ level by decide +kernel)
    (hh.trans (bound (h.family.sub ht) hg h₁ h₂))
variable {w y : K}
theorem node_twist_ring (a b c : K) :
    σ a * (a*b) + c * σ (a*b) = σ a * (a*b+c*b^p) := by
  rw [map_mul,mul_add,mul_left_comm c]
  rfl
theorem Lift.twisted (W : Lift u f z (value w P)) (h : Marked u f s P Q R) (hz : z ∈ s) :
    turn (value w P) * W.read w + value w Q * turn (W.read w) =
      turn (value w P) * value w R := by
  have hu := (W.cap w).trans (Nat.add_le_add_left (smallP h w) _)
  have hv := (value_degree w R).trans (h.height.trans (Nat.add_le_add_left (Cut.small_width h) _))
  have hp := (turn_degree _).le.trans (smallP h w)
  have hq := smallQ h w
  apply hit_ident h.family hz ((Polynomial.natDegree_add_le ..).trans
    ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hu))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hq ((turn_degree _).le.trans hu)))).trans
      (by decide)))
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hp hv).trans (by decide)))
  intro i hi
  have he := mix_site h (h.marked z hz i hi) w w
  rw [mix_self] at he
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,
    eval_turn,eval_turn,W.at_hit hi,he]
  exact node_twist_ring _ _ _
theorem Lift.twisted_diff (W : Lift u f z (value w P)) (B : Lift u f y (value w P))
    (h : Marked u f s P Q R) (hz : z ∈ s) (hy : y ∈ s) :
    turn (value w P) * (W.read w - B.read w) =
      -value w Q * turn (W.read w - B.read w) := by
  rw [map_sub,mul_sub,mul_sub,neg_mul,neg_mul]
  linear_combination W.twisted h hz - B.twisted h hy
end Koala73.Slices.Orbit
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem norm_product (x y : Polynomial K) (n : ℕ) :
    cycleProd (x*y) n = cycleProd x n * cycleProd y n := by
  induction n with
  | zero => simp [cycleProd]
  | succ n ih => rw [cycleProd,cycleProd,cycleProd,ih,map_mul];ring
theorem norm_rotate (x : Polynomial K) (n : ℕ) :
    x * cycleProd (turn x) n = cycleProd x n * turn^[n] x := by
  induction n with
  | zero => simp [cycleProd]
  | succ n ih =>
    rw [cycleProd,cycleProd,Function.iterate_succ_apply',
      ← map_mul,ih,map_mul,mul_assoc]
theorem norm_turn (x : Polynomial K) : cycleProd (turn x) 6 = cycleProd x 6 := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  apply mul_left_cancel₀ hx
  rw [norm_rotate,turn_six,mul_comm x (cycleProd ..)]
theorem norm_identity (h : Marked u f s P Q R) (z : K) :
    cycleProd (value z P) 6 = cycleProd (-value z Q) 6 := by
  obtain ⟨t,_,ht,hc⟩ := clean h
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht)
  have he : value z P * turn (-value w Q) = value w P * turn (-value z Q) := by
    rw [map_neg,map_neg,mul_neg,mul_neg,aligned h z w]
  have hh := congrArg (fun y => cycleProd y 6) he
  rw [norm_product,norm_product,norm_turn,norm_turn,(hc w hw).same,
    mul_comm _ (cycleProd (-value z Q) 6)] at hh
  exact mul_right_cancel₀ (cycle_height (neg_ne_zero.mpr (hc w hw).right.1) 6).1 hh
end Koala73.Slices.Orbit
end
end
