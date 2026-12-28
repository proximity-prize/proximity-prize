import ProximityPrize.SubmissionLower.QuinticCurve
import ProximityPrize.SubmissionLower.QuinticGrid0
import ProximityPrize.SubmissionLower.QuinticGrid1
import ProximityPrize.SubmissionLower.QuinticGrid2
import ProximityPrize.SubmissionLower.QuinticGrid3
import ProximityPrize.SubmissionLower.QuinticGrid4
import ProximityPrize.SubmissionLower.QuinticGrid5
import ProximityPrize.SubmissionLower.QuinticGrid6
import ProximityPrize.SubmissionLower.QuinticGrid7
import ProximityPrize.SubmissionLower.Sky008
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.JointSources
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.QuinticBase
import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.Benchmark.TargetLower
set_option linter.all false
set_option Elab.async false

section AgMerge_QuinticSupply
section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift.Mixed7112
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem clear_pow (P : Polynomial L) (hp : P ≠ 0) (n : ℕ) : Clears (P^n) P := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih.first
    obtain ⟨b,hb⟩ := ih.second
    rw [pow_succ]
    refine ⟨mul_ne_zero ih.regular hp, ⟨a + P.derivative,?_⟩, ⟨b + a*P.derivative + P*hasse2 P,?_⟩⟩
    · rw [derivative_mul]
      linear_combination P*ha
    · rw [hasse2_mul]
      linear_combination P*hb + P*P.derivative*ha

private theorem clear_join {P Q R T : Polynomial L} (p : Clears P R) (q : Clears Q T) :
    Clears (P*Q) (R*T) := by
  obtain ⟨a,ha⟩ := p.first
  obtain ⟨b,hb⟩ := p.second
  obtain ⟨c,hc⟩ := q.first
  obtain ⟨d,hd⟩ := q.second
  refine ⟨mul_ne_zero p.regular q.regular, ⟨T*a+R*c,?_⟩, ⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
  · rw [derivative_mul]
    linear_combination T*Q*ha+R*P*hc
  · rw [hasse2_mul]
    linear_combination T^2*Q*hb + R^2*P*hd + R*T^2*Q.derivative*ha + R*T*P*a*hc

private theorem clear_prod (S : Finset L) (f : L → L) (e : L → ℕ) :
    Clears (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))^e x) (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact clear_join (clear_pow _ (X_sub_C_ne_zero _) _) ih

private theorem split_from_roots (s : Finset L) (e : L → ℕ) (f : L → L)
    (hf : Function.Injective f) {b C₀ : ℕ} {H : Polynomial L}
    (hprod : H = ∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))^e x)
    (hc : H.natDegree+2*s.card ≤ C₀)
    (hb : H.natDegree ≤ b + (s.filter fun x => e x = 1).card) : SplitAt H C₀ b := by
  let s₁ := s.filter fun x => e x = 1
  let s₂ := s.filter fun x => ¬e x = 1
  let K₀ := ∏ x ∈ s₂, (Polynomial.X - Polynomial.C (f x))^e x
  have hK : H = K₀ * ∏ y ∈ s₁.image f, (Polynomial.X - Polynomial.C y) := by
    rw [prod_image hf.injOn,mul_comm,hprod]
    symm
    refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x => e x = 1)
      (fun x => (Polynomial.X - Polynomial.C (f x))^e x))
    apply congrArg (· * K₀)
    refine prod_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2,pow_one]
  have hclr : Clears H (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))) := hprod.symm ▸ clear_prod s f e
  refine ⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C (f x))]
    simpa only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
  · have hne : K₀ ≠ 0 := by
      intro h
      exact hclr.regular (by rw [hK,h,zero_mul])
    have ht := congrArg natDegree hK
    rw [natDegree_mul hne (monic_prod_X_sub_C (fun y : L => y) (s₁.image f)).ne_zero,
        natDegree_prod_of_monic (s₁.image f) (fun y => Polynomial.X - Polynomial.C y) (fun y _ => monic_X_sub_C y)] at ht
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
    change H.natDegree ≤ b + s₁.card at hb
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold K₀
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun z hz => ?_
    have hne : x ≠ z := fun he => (mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))

private theorem both_splits (H : Polynomial L) (hm : H.Monic) :
    ∃ m ≤ H.natDegree, ∀ φ : L →+* L, SplitAt (H.map φ)
      (2*H.natDegree+m) (H.natDegree-m) := by
  let s := H.roots.toFinset
  let e := fun x => H.roots.count x
  let t := s.filter fun x => e x = 1
  have hd : ∑ x ∈ s, e x = H.natDegree :=
    (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
  have hP : ∀ (φ : L →+* L), H.map φ = ∏ x ∈ s, (Polynomial.X - Polynomial.C (φ x))^e x := by
    intro φ
    have h := (IsAlgClosed.splits H).eq_prod_roots
    rw [hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
    conv_lhs => rw [h]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have he (x : L) (hx : x ∈ s) : 0 < e x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have hsmall : s.card ≤ H.natDegree := by
    rw [←hd]
    simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _ => (1:ℕ)) he)
  have hlow : 2*s.card ≤ H.natDegree + t.card := by
    have he' : ∑ _x ∈ s, (2:ℕ) ≤ ∑ x ∈ s, (e x + if e x = 1 then 1 else 0) := by
      exact sum_le_sum fun x hx => by have := he x hx; split <;> omega
    rw [sum_add_distrib,←sum_filter,hd] at he'
    simpa [t,mul_comm] using he'
  have ht : t.card ≤ H.natDegree := (Finset.card_filter_le ..).trans hsmall
  refine ⟨t.card,ht,fun φ => split_from_roots s e φ φ.injective (hP φ) ?_ ?_⟩
  · rw [natDegree_map_eq_of_injective φ.injective]; omega
  rw [natDegree_map_eq_of_injective φ.injective]
  change H.natDegree ≤ H.natDegree-t.card + t.card
  omega

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 210000
def splitMap (i : Fin 2) : L →+* L := if i=0 then RingHom.id L else frobenius L K1.p
theorem twist_map_eq : (frobenius L K1.p).comp (algebraMap K L) =
    (algebraMap K L).comp σ := by
  apply RingHom.ext
  intro z
  change (algebraMap K L z)^K1.p = algebraMap K L (z^K1.p)
  exact (_root_.map_pow _ _ _).symm

theorem extAt_lift (i : Fin 2) : (extAt 0 B).map (splitMap i) = extAt i B := by
  fin_cases i
  · exact Polynomial.map_id
  · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
      (B.map σ).map (algebraMap K L)
    rw [Polynomial.map_map,Polynomial.map_map,twist_map_eq]

/-- Both trims use the same roots transported by the action on coefficients. -/
theorem lift_charts (c : Chord r g t B V F a w) (hc : h ≤ B.natDegree) :
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      (∃ m ≤ h, ∀ i, SplitAt (D.block i) (2*h+m) (h-m)) := by
  let D := poles c
  obtain ⟨H,hm,hd,hv⟩ := K1_14.trim (extAt 0 B) h (hc.trans_eq (extdeg 0 B).symm)
  let φ := splitMap
  let T : Fin 2 → Polynomial L := fun i => H.map (φ i)
  have hv' (i) : T i ∣ D.block i := by
    change H.map (φ i) ∣ normalize (extAt i B)
    rw [dvd_normalize_iff,←extAt_lift i]
    exact Polynomial.map_dvd (φ i) hv
  let Q : PoleData h := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := fun i => hm.map (φ i)
    degree := fun i => (natDegree_map_eq_of_injective (φ i).injective H).trans hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_,?_⟩
  · exact fun j i ht => nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
  · intro z hz j
    obtain ⟨ha,hb⟩ := pair c hz j
    exact ⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
  · have hs := both_splits H hm
    rw [hd] at hs
    obtain ⟨m,hl,ht⟩ := hs
    exact ⟨m,hl,fun i => ht (φ i)⟩

set_option maxHeartbeats 2200000 in
theorem simultaneous (c : Chord r g t B V F a w)
    (lo : 951 ≤ h) (hi : h ≤ B.natDegree) (cap : h ≤ 5460) :
    ∃ m ≤ h, ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m →
      HasMixedLift g w t h τ C := by
  obtain ⟨D,hc,hn,hr,m,hm,b⟩ := lift_charts c hi
  refine ⟨m,hm,fun C τ hl hu ht => ⟨by omega,hu,D,hc,hn,hr,h-m,by omega,?_⟩⟩
  intro i
  obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := b i
  exact ⟨R,M,S,h₀,h₁,h₂.trans hl,h₃,h₄,h₅⟩

end Atlas71.Lift.Mixed7112
end

end
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
private theorem extendCols (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n → 60 * f (m+k) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+n) = b := by
  suffices he : 60 * tally f (m+n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [Nat.add_succ, tally, mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n →
      60 * (f (m+2*k) + f (m+2*k+1)) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+2*n) = b := by
  suffices he : 60 * tally f (m+2*n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [show m+2*n.succ = m+2*n+1+1 by omega, tally, tally, add_assoc,
      mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

private theorem tableParts {a b c d x y z v : ℤ}
    (ha : a = x) (hb : b = y) (hc : c = z) (hd : d = v) :
    Table.mk a b c d = Table.mk x y z v := by rw [ha, hb, hc, hd]

private theorem stat37000_0_0 : tally (fun a => (atoms 37000 12145 a : ℤ)) 6073 = 607775279053 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)) 0 6073
    (fun i => let x := (i:ℤ); -20*x^3+1110030*x^2+1110050*x)
    0 607775279053 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_0_1 : tally (fun a => (atoms 37000 12145 a : ℤ)) 12146 = 1140872012757 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)) 6073 6073
    (fun i => let x := (i:ℤ); 20*x^3-1110060*x^2+11270654680*x)
    607775279053 1140872012757 stat37000_0_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat37000_1_0 : tally (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 6073 = 24910162978108244 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 0 6073
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+41071110015*x^2+41071109970*x)
    0 24910162978108244 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_1_1 : tally (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 12146 = 48913429701498232 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 6073 6073
    (fun i => let x := (i:ℤ); 15*x^4+121410*x^3-42177732015*x^2+485455273889310*x)
    24910162978108244 48913429701498232 stat37000_1_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat37000_2_0 : tally (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 6073 = 7267432959441732 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 0 6073
    (fun i => let x := (i:ℤ); -45*x^4+2220090*x^3+45*x^2-2220090*x)
    0 7267432959441732 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_2_1 : tally (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 12146 = 18020580366618800 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 6073 6073
    (fun i => let x := (i:ℤ); 15*x^4-375690*x^3-14587190715*x^2+205323151817910*x)
    7267432959441732 18020580366618800 stat37000_2_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat37000_3_0 : tally (spread 37000 12145) 6073 = 2796128577978523570896 := by
  refine extendCols (spread 37000 12145) 0 6073
    (fun i => let x := (i:ℤ); -960*x^5+59772540*x^4-903243831480*x^3+8043457766704260*x^2+8044361070309240*x)
    0 2796128577978523570896 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_3_1 : tally (spread 37000 12145) 12146 = 4857088495859617909152 := by
  refine extendCols (spread 37000 12145) 6073 6073
    (fun i => let x := (i:ℤ); 384*x^5-20014740*x^4+310889567400*x^3-5257917859640940*x^2+44787756357941372376*x)
    2796128577978523570896 4857088495859617909152 stat37000_3_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats37000 : table 37000 12145 = ⟨1140872012757,48913429701498232,18020580366618800,4857088495859617909152⟩ :=
  tableParts stat37000_0_1 stat37000_1_1 stat37000_2_1 stat37000_3_1

private theorem score37000_27107_0 : tally (columnRank 27107 37000 12145) 751 = 2192181461721504 := by
  refine extendCols (columnRank 27107 37000 12145) 0 751
    (fun i => let x := (i:ℤ); 240*x^4-22808880*x^3+249871739880*x^2+249894549000*x)
    0 2192181461721504 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (0+k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 12145 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27107_1 : tally (columnRank 27107 37000 12145) 2251 = 16912048674419004 := by
  refine extendPairs (columnRank 27107 37000 12145) 751 750
    (fun i => let x := (i:ℤ); 10320*x^4-176699040*x^3+797181978360*x^2+674742353245800*x)
    2192181461721504 16912048674419004 score37000_27107_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (751+2*k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k):ℕ)+radius 12145 (751+2*k)-1)+1).toNat/2) = 750-k := by
    unfold radius; omega
  have hr0 : radius 12145 (751+2*k) = (751+2*k) := by unfold radius; omega
  have hc1 : min (radius 12145 (751+2*k+1)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k+1):ℕ)+radius 12145 (751+2*k+1)-1)+1).toNat/2) = 750-k := by
    unfold radius; omega
  have hr1 : radius 12145 (751+2*k+1) = (751+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 750 by omega)]
  ring

private theorem score37000_27107_2 : tally (columnRank 27107 37000 12145) 6073 = 79277101885237908 := by
  refine extendCols (columnRank 27107 37000 12145) 2251 3822
    (fun i => let x := (i:ℤ); 630*x^4-18217260*x^3+108609784290*x^2+794875345393140*x)
    16912048674419004 79277101885237908 score37000_27107_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (2251+k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2251+k):ℕ)+radius 12145 (2251+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (2251+k) = (2251+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27107_3 : tally (columnRank 27107 37000 12145) 12146 = 106089467917499400 := by
  refine extendCols (columnRank 27107 37000 12145) 6073 6073
    (fun i => let x := (i:ℤ); -810*x^4+21704580*x^3-217621378350*x^2+967445628640740*x)
    79277101885237908 106089467917499400 score37000_27107_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (6073+k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (6073+k) ≤ 12145 by omega)]
  ring

theorem score37000_27107 : nodeFee 37000 12145 27107 = 106089467917499400 := score37000_27107_3

private theorem score37000_27115_0 : tally (columnRank 27115 37000 12145) 753 = 2204435160970068 := by
  refine extendCols (columnRank 27115 37000 12145) 0 753
    (fun i => let x := (i:ℤ); 240*x^4-22810800*x^3+249978302760*x^2+250001113800*x)
    0 2204435160970068 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (0+k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 12145 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27115_1 : tally (columnRank 27115 37000 12145) 2259 = 17026599768234588 := by
  refine extendPairs (columnRank 27115 37000 12145) 753 753
    (fun i => let x := (i:ℤ); 10320*x^4-176707680*x^3+797060793720*x^2+676650835689720*x)
    2204435160970068 17026599768234588 score37000_27115_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (753+2*k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k):ℕ)+radius 12145 (753+2*k)-1)+1).toNat/2) = 753-k := by
    unfold radius; omega
  have hr0 : radius 12145 (753+2*k) = (753+2*k) := by unfold radius; omega
  have hc1 : min (radius 12145 (753+2*k+1)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k+1):ℕ)+radius 12145 (753+2*k+1)-1)+1).toNat/2) = 753-k := by
    unfold radius; omega
  have hr1 : radius 12145 (753+2*k+1) = (753+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 753 by omega)]
  ring

private theorem score37000_27115_2 : tally (columnRank 27115 37000 12145) 6073 = 79325045790519948 := by
  refine extendCols (columnRank 27115 37000 12145) 2259 3814
    (fun i => let x := (i:ℤ); 630*x^4-18202860*x^3+108246835170*x^2+797032336639860*x)
    17026599768234588 79325045790519948 score37000_27115_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (2259+k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2259+k):ℕ)+radius 12145 (2259+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (2259+k) = (2259+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27115_3 : tally (columnRank 27115 37000 12145) 12146 = 106163909666683728 := by
  refine extendCols (columnRank 27115 37000 12145) 6073 6073
    (fun i => let x := (i:ℤ); -810*x^4+21710340*x^3-217734445710*x^2+968181643550340*x)
    79325045790519948 106163909666683728 score37000_27115_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (6073+k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (6073+k) ≤ 12145 by omega)]
  ring

theorem score37000_27115 : nodeFee 37000 12145 27115 = 106163909666683728 := score37000_27115_3

private theorem stat52000_0_0 : tally (fun a => (atoms 52000 17068 a : ℤ)) 8535 = 1687012680100 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)) 0 8535
    (fun i => let x := (i:ℤ); -20*x^3+1560030*x^2+1560050*x)
    0 1687012680100 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_0_1 : tally (fun a => (atoms 52000 17068 a : ℤ)) 17069 = 3166406862075 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)) 8535 8534
    (fun i => let x := (i:ℤ); 20*x^3-1560030*x^2+22257890650*x)
    1687012680100 3166406862075 stat52000_0_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat52000_1_0 : tally (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 8535 = 97175197509044820 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 0 8535
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+81121560015*x^2+81121559970*x)
    0 97175197509044820 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_1_1 : tally (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 17069 = 190790844251530650 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 8535 8534
    (fun i => let x := (i:ℤ); 15*x^4+170670*x^3-83306690715*x^2+1347370281812430*x)
    97175197509044820 190790844251530650 stat52000_1_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat52000_2_0 : tally (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 8535 = 28351614431534460 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 0 8535
    (fun i => let x := (i:ℤ); -45*x^4+3120090*x^3+45*x^2-3120090*x)
    0 28351614431534460 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_2_1 : tally (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 17069 = 70289063609269590 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 8535 8534
    (fun i => let x := (i:ℤ); 15*x^4-527970*x^3-28811722755*x^2+569857645626630*x)
    28351614431534460 70289063609269590 stat52000_2_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat52000_3_0 : tally (spread 52000 17068) 8535 = 15329190292904050479840 := by
  refine extendCols (spread 52000 17068) 0 8535
    (fun i => let x := (i:ℤ); -960*x^5+84003240*x^4-1783983255120*x^3+22327165924636920*x^2+22328949991896240*x)
    0 15329190292904050479840 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_3_1 : tally (spread 52000 17068) 17069 = 26625647151426873586656 := by
  refine extendCols (spread 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); 384*x^5-28127640*x^4+613987476240*x^3-14594172964235880*x^2+174697724629847433456*x)
    15329190292904050479840 26625647151426873586656 stat52000_3_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats52000 : table 52000 17068 = ⟨3166406862075,190790844251530650,70289063609269590,26625647151426873586656⟩ :=
  tableParts stat52000_0_1 stat52000_1_1 stat52000_2_1 stat52000_3_1

private theorem score52000_38096_0 : tally (columnRank 38096 52000 17068) 1055 = 8541296922132480 := by
  refine extendCols (columnRank 38096 52000 17068) 0 1055
    (fun i => let x := (i:ℤ); 240*x^4-32055480*x^3+493520514240*x^2+493552569960*x)
    0 8541296922132480 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (0+k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 17068 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38096_1 : tally (columnRank 38096 52000 17068) 3163 = 65944453984826388 := by
  refine extendPairs (columnRank 38096 52000 17068) 1055 1054
    (fun i => let x := (i:ℤ); 10320*x^4-248337120*x^3+1574670703800*x^2+1871826914910360*x)
    8541296922132480 65944453984826388 score52000_38096_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (1055+2*k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2) = 1054-k := by
    unfold radius; omega
  have hr0 : radius 17068 (1055+2*k) = (1055+2*k) := by unfold radius; omega
  have hc1 : min (radius 17068 (1055+2*k+1)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2) = 1054-k := by
    unfold radius; omega
  have hr1 : radius 17068 (1055+2*k+1) = (1055+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1054 by omega)]
  ring

private theorem score52000_38096_2 : tally (columnRank 38096 52000 17068) 8535 = 309237077919199320 := by
  refine extendCols (columnRank 38096 52000 17068) 3163 5372
    (fun i => let x := (i:ℤ); 630*x^4-25603380*x^3+214554161970*x^2+2205961348034700*x)
    65944453984826388 309237077919199320 score52000_38096_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (3163+k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3163+k):ℕ)+radius 17068 (3163+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (3163+k) = (3163+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38096_3 : tally (columnRank 38096 52000 17068) 17069 = 413802693640575540 := by
  refine extendCols (columnRank 38096 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); -810*x^4+30501180*x^3-429764912190*x^2+2684842568661420*x)
    309237077919199320 413802693640575540 score52000_38096_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (8535+k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (8535+k) ≤ 17068 by omega)]
  ring

theorem score52000_38096 : nodeFee 52000 17068 38096 = 413802693640575540 := score52000_38096_3

private theorem score52000_38097_0 : tally (columnRank 38097 52000 17068) 1055 = 8541639824815680 := by
  refine extendCols (columnRank 38097 52000 17068) 0 1055
    (fun i => let x := (i:ℤ); 240*x^4-32055720*x^3+493539234600*x^2+493571290560*x)
    0 8541639824815680 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (0+k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 17068 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38097_1 : tally (columnRank 38097 52000 17068) 3165 = 66020915368297440 := by
  refine extendPairs (columnRank 38097 52000 17068) 1055 1055
    (fun i => let x := (i:ℤ); 10320*x^4-248343360*x^3+1574742545760*x^2+1871904349515120*x)
    8541639824815680 66020915368297440 score52000_38097_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (1055+2*k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2) = 1055-k := by
    unfold radius; omega
  have hr0 : radius 17068 (1055+2*k) = (1055+2*k) := by unfold radius; omega
  have hc1 : min (radius 17068 (1055+2*k+1)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2) = 1054-k := by
    unfold radius; omega
  have hr1 : radius 17068 (1055+2*k+1) = (1055+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1055 by omega), Nat.cast_sub (show k ≤ 1054 by omega)]
  ring

private theorem score52000_38097_2 : tally (columnRank 38097 52000 17068) 8535 = 309253710049570440 := by
  refine extendCols (columnRank 38097 52000 17068) 3165 5370
    (fun i => let x := (i:ℤ); 630*x^4-25599060*x^3+214413579810*x^2+2206923350118300*x)
    66020915368297440 309253710049570440 score52000_38097_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (3165+k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3165+k):ℕ)+radius 17068 (3165+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (3165+k) = (3165+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38097_3 : tally (columnRank 38097 52000 17068) 17069 = 413828515119592440 := by
  refine extendCols (columnRank 38097 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); -810*x^4+30501900*x^3-429784771590*x^2+2685024219348900*x)
    309253710049570440 413828515119592440 score52000_38097_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (8535+k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (8535+k) ≤ 17068 by omega)]
  ring

theorem score52000_38097 : nodeFee 52000 17068 38097 = 413828515119592440 := score52000_38097_3

private theorem score52000_38107_0 : tally (columnRank 38107 52000 17068) 1058 = 8591944884853248 := by
  refine extendCols (columnRank 38107 52000 17068) 0 1058
    (fun i => let x := (i:ℤ); 240*x^4-32058120*x^3+493726438200*x^2+493758496560*x)
    0 8591944884853248 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (0+k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 17068 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38107_1 : tally (columnRank 38107 52000 17068) 3174 = 66381551936816868 := by
  refine extendPairs (columnRank 38107 52000 17068) 1058 1058
    (fun i => let x := (i:ℤ); 10320*x^4-248343840*x^3+1574343397560*x^2+1877403402096840*x)
    8591944884853248 66381551936816868 score52000_38107_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (1058+2*k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k):ℕ)+radius 17068 (1058+2*k)-1)+1).toNat/2) = 1058-k := by
    unfold radius; omega
  have hr0 : radius 17068 (1058+2*k) = (1058+2*k) := by unfold radius; omega
  have hc1 : min (radius 17068 (1058+2*k+1)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k+1):ℕ)+radius 17068 (1058+2*k+1)-1)+1).toNat/2) = 1058-k := by
    unfold radius; omega
  have hr1 : radius 17068 (1058+2*k+1) = (1058+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1058 by omega)]
  ring

private theorem score52000_38107_2 : tally (columnRank 38107 52000 17068) 8535 = 309420054290321568 := by
  refine extendCols (columnRank 38107 52000 17068) 3174 5361
    (fun i => let x := (i:ℤ); 630*x^4-25583580*x^3+213852766770*x^2+2211819970482180*x)
    66381551936816868 309420054290321568 score52000_38107_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (3174+k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3174+k):ℕ)+radius 17068 (3174+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (3174+k) = (3174+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38107_3 : tally (columnRank 38107 52000 17068) 17069 = 414086776883239068 := by
  refine extendCols (columnRank 38107 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); -810*x^4+30509100*x^3-429983385390*x^2+2686841064189900*x)
    309420054290321568 414086776883239068 score52000_38107_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (8535+k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (8535+k) ≤ 17068 by omega)]
  ring

theorem score52000_38107 : nodeFee 52000 17068 38107 = 414086776883239068 := score52000_38107_3

private theorem stat75000_0_0 : tally (fun a => (atoms 75000 24618 a : ℤ)) 12310 = 5061338022975 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)) 0 12310
    (fun i => let x := (i:ℤ); -20*x^3+2250030*x^2+2250050*x)
    0 5061338022975 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_0_1 : tally (fun a => (atoms 75000 24618 a : ℤ)) 24619 = 9500101181200 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)) 12310 12309
    (fun i => let x := (i:ℤ); 20*x^3-2250030*x^2+46302061150*x)
    5061338022975 9500101181200 stat75000_0_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat75000_1_0 : tally (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 12310 = 420495721532145870 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 0 12310
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+168752250015*x^2+168752249970*x)
    0 420495721532145870 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_1_1 : tally (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 24619 = 825617135787445150 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 12310 12309
    (fun i => let x := (i:ℤ); 15*x^4+246170*x^3-173297963715*x^2+4042609808350930*x)
    420495721532145870 825617135787445150 stat75000_1_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat75000_2_0 : tally (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 12310 = 122686109427062610 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 0 12310
    (fun i => let x := (i:ℤ); -45*x^4+4500090*x^3+45*x^2-4500090*x)
    0 122686109427062610 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_2_1 : tally (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 24619 = 304173758244669940 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 12310 12309
    (fun i => let x := (i:ℤ); 15*x^4-761470*x^3-59936952255*x^2+1709819363491630*x)
    122686109427062610 304173758244669940 stat75000_2_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat75000_3_0 : tally (spread 75000 24618) 12310 = 95669520702656828458440 := by
  refine extendCols (spread 75000 24618) 0 12310
    (fun i => let x := (i:ℤ); -960*x^5+121158240*x^4-3711163425120*x^3+66989818326511920*x^2+66993529611096240*x)
    0 95669520702656828458440 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_3_1 : tally (spread 75000 24618) 24619 = 166175507773391827827696 := by
  refine extendCols (spread 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); 384*x^5-40568640*x^4+1277253534240*x^3-43787061278096880*x^2+755980214444442897456*x)
    95669520702656828458440 166175507773391827827696 stat75000_3_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats75000 : table 75000 24618 = ⟨9500101181200,825617135787445150,304173758244669940,166175507773391827827696⟩ :=
  tableParts stat75000_0_1 stat75000_1_1 stat75000_2_1 stat75000_3_1

private theorem score75000_54946_0 : tally (columnRank 54946 75000 24618) 1521 = 36920959187639436 := by
  refine extendCols (columnRank 54946 75000 24618) 0 1521
    (fun i => let x := (i:ℤ); 240*x^4-46233480*x^3+1026650445240*x^2+1026696678960*x)
    0 36920959187639436 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (0+k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 24618 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54946_1 : tally (columnRank 54946 75000 24618) 4563 = 285446483637817788 := by
  refine extendPairs (columnRank 54946 75000 24618) 1521 1521
    (fun i => let x := (i:ℤ); 10320*x^4-358190880*x^3+3276073723800*x^2+5613200120991480*x)
    36920959187639436 285446483637817788 score75000_54946_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (1521+2*k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k):ℕ)+radius 24618 (1521+2*k)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr0 : radius 24618 (1521+2*k) = (1521+2*k) := by unfold radius; omega
  have hc1 : min (radius 24618 (1521+2*k+1)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k+1):ℕ)+radius 24618 (1521+2*k+1)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr1 : radius 24618 (1521+2*k+1) = (1521+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1521 by omega)]
  ring

private theorem score75000_54946_2 : tally (columnRank 54946 75000 24618) 12310 = 1338115936240639920 := by
  refine extendCols (columnRank 54946 75000 24618) 4563 7747
    (fun i => let x := (i:ℤ); 630*x^4-36925380*x^3+446224250970*x^2+6619154864195700*x)
    285446483637817788 1338115936240639920 score75000_54946_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (4563+k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4563+k):ℕ)+radius 24618 (4563+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (4563+k) = (4563+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54946_3 : tally (columnRank 54946 75000 24618) 24619 = 1790622868545499440 := by
  refine extendCols (columnRank 54946 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); -810*x^4+43992180*x^3-894023198190*x^2+8055561541638420*x)
    1338115936240639920 1790622868545499440 score75000_54946_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (12310+k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (12310+k) ≤ 24618 by omega)]
  ring

theorem score75000_54946 : nodeFee 75000 24618 54946 = 1790622868545499440 := score75000_54946_3

private theorem score75000_54947_0 : tally (columnRank 54947 75000 24618) 1522 = 36968778518734860 := by
  refine extendCols (columnRank 54947 75000 24618) 0 1522
    (fun i => let x := (i:ℤ); 240*x^4-46233720*x^3+1026677445600*x^2+1026723679560*x)
    0 36968778518734860 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (0+k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 24618 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54947_1 : tally (columnRank 54947 75000 24618) 4564 = 285565552295317728 := by
  refine extendPairs (columnRank 54947 75000 24618) 1522 1521
    (fun i => let x := (i:ℤ); 10320*x^4-358176480*x^3+3275640067800*x^2+5616637022532840*x)
    36968778518734860 285565552295317728 score75000_54947_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (1522+2*k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k):ℕ)+radius 24618 (1522+2*k)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr0 : radius 24618 (1522+2*k) = (1522+2*k) := by unfold radius; omega
  have hc1 : min (radius 24618 (1522+2*k+1)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k+1):ℕ)+radius 24618 (1522+2*k+1)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr1 : radius 24618 (1522+2*k+1) = (1522+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1521 by omega)]
  ring

private theorem score75000_54947_2 : tally (columnRank 54947 75000 24618) 12310 = 1338165835561159008 := by
  refine extendCols (columnRank 54947 75000 24618) 4564 7746
    (fun i => let x := (i:ℤ); 630*x^4-36923580*x^3+446132263770*x^2+6620263694515980*x)
    285565552295317728 1338165835561159008 score75000_54947_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (4564+k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4564+k):ℕ)+radius 24618 (4564+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (4564+k) = (4564+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54947_3 : tally (columnRank 54947 75000 24618) 24619 = 1790700339437894508 := by
  refine extendCols (columnRank 54947 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); -810*x^4+43992900*x^3-894051841590*x^2+8055939422115900*x)
    1338165835561159008 1790700339437894508 score75000_54947_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (12310+k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (12310+k) ≤ 24618 by omega)]
  ring

theorem score75000_54947 : nodeFee 75000 24618 54947 = 1790700339437894508 := score75000_54947_3

private theorem score75000_54962_0 : tally (columnRank 54962 75000 24618) 1527 = 37218682235647440 := by
  refine extendCols (columnRank 54962 75000 24618) 0 1527
    (fun i => let x := (i:ℤ); 240*x^4-46237320*x^3+1027082451000*x^2+1027128688560*x)
    0 37218682235647440 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (0+k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 24618 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54962_1 : tally (columnRank 54962 75000 24618) 4579 = 287354241726184188 := by
  refine extendPairs (columnRank 54962 75000 24618) 1527 1526
    (fun i => let x := (i:ℤ); 10320*x^4-358166880*x^3+3274507911000*x^2+5635432724878440*x)
    37218682235647440 287354241726184188 score75000_54962_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (1527+2*k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k):ℕ)+radius 24618 (1527+2*k)-1)+1).toNat/2) = 1526-k := by
    unfold radius; omega
  have hr0 : radius 24618 (1527+2*k) = (1527+2*k) := by unfold radius; omega
  have hc1 : min (radius 24618 (1527+2*k+1)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k+1):ℕ)+radius 24618 (1527+2*k+1)-1)+1).toNat/2) = 1526-k := by
    unfold radius; omega
  have hr1 : radius 24618 (1527+2*k+1) = (1527+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1526 by omega)]
  ring

private theorem score75000_54962_2 : tally (columnRank 54962 75000 24618) 12310 = 1338914429468862048 := by
  refine extendCols (columnRank 54962 75000 24618) 4579 7731
    (fun i => let x := (i:ℤ); 630*x^4-36896580*x^3+444752887770*x^2+6636878978097780*x)
    287354241726184188 1338914429468862048 score75000_54962_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (4579+k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4579+k):ℕ)+radius 24618 (4579+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (4579+k) = (4579+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54962_3 : tally (columnRank 54962 75000 24618) 24619 = 1791862616020866048 := by
  refine extendCols (columnRank 54962 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); -810*x^4+44003700*x^3-894481535790*x^2+8061608692818900*x)
    1338914429468862048 1791862616020866048 score75000_54962_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (12310+k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (12310+k) ≤ 24618 by omega)]
  ring

theorem score75000_54962 : nodeFee 75000 24618 54962 = 1791862616020866048 := score75000_54962_3

private theorem stat88021_0_0 : tally (fun a => (atoms 88021 28892 a : ℤ)) 14447 = 8181321537424 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)) 0 14447
    (fun i => let x := (i:ℤ); -20*x^3+2640660*x^2+2640680*x)
    0 8181321537424 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_0_1 : tally (fun a => (atoms 88021 28892 a : ℤ)) 28893 = 15356474362984 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)) 14447 14446
    (fun i => let x := (i:ℤ); 20*x^3-2640660*x^2+63774507640*x)
    8181321537424 15356474362984 stat88021_0_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat88021_1_0 : tally (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 14447 = 797709452572228056 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 0 14447
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+232433533875*x^2+232433533830*x)
    0 797709452572228056 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_1_1 : tally (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 28893 = 1566271477098913416 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 14447 14446
    (fun i => let x := (i:ℤ); 15*x^4+288910*x^3-238694574735*x^2+6534814362041810*x)
    797709452572228056 1566271477098913416 stat88021_1_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat88021_2_0 : tally (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 14447 = 232744048579890456 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 0 14447
    (fun i => let x := (i:ℤ); -45*x^4+5281350*x^3+45*x^2-5281350*x)
    0 232744048579890456 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_2_1 : tally (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 28893 = 577046461684038576 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 14447 14446
    (fun i => let x := (i:ℤ); 15*x^4-893670*x^3-82554989595*x^2+2763891499796250*x)
    232744048579890456 577046461684038576 stat88021_2_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat88021_3_0 : tally (spread 88021 28892) 14447 = 212999931019363424629056 := by
  refine extendCols (spread 88021 28892) 0 14447
    (fun i => let x := (i:ℤ); -960*x^5+142192560*x^4-5111618309520*x^3+108288489331276800*x^2+108293601091779840*x)
    0 212999931019363424629056 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_3_1 : tally (spread 88021 28892) 28893 = 369979375806035561475168 := by
  refine extendCols (spread 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); 384*x^5-47611920*x^4+1759252833360*x^3-70781476543231200*x^2+1434186357441465245376*x)
    212999931019363424629056 369979375806035561475168 stat88021_3_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats88021 : table 88021 28892 = ⟨15356474362984,1566271477098913416,577046461684038576,369979375806035561475168⟩ :=
  tableParts stat88021_0_1 stat88021_1_1 stat88021_2_1 stat88021_3_1

private theorem score88021_64486_0 : tally (columnRank 64486 88021 28892) 1786 = 70108637786523264 := by
  refine extendCols (columnRank 64486 88021 28892) 0 1786
    (fun i => let x := (i:ℤ); 240*x^4-54260280*x^3+1414093610280*x^2+1414147870800*x)
    0 70108637786523264 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64486_1 : tally (columnRank 64486 88021 28892) 5356 = 541662222285458664 := by
  refine extendPairs (columnRank 64486 88021 28892) 1786 1785
    (fun i => let x := (i:ℤ); 10320*x^4-420361440*x^3+4511841344760*x^2+9077575896223800*x)
    70108637786523264 541662222285458664 score88021_64486_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1786+2*k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1786+2*k) = (1786+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1786+2*k+1)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1786+2*k+1) = (1786+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1785 by omega)]
  ring

private theorem score88021_64486_2 : tally (columnRank 64486 88021 28892) 14447 = 2538547947162475404 := by
  refine extendCols (columnRank 64486 88021 28892) 5356 9091
    (fun i => let x := (i:ℤ); 630*x^4-43334460*x^3+614524221090*x^2+10700763730702740*x)
    541662222285458664 2538547947162475404 score88021_64486_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5356+k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5356+k):ℕ)+radius 28892 (5356+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5356+k) = (5356+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64486_3 : tally (columnRank 64486 88021 28892) 28893 = 3397047304200218700 := by
  refine extendCols (columnRank 64486 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51630300*x^3-1231421759910*x^2+13022140782117780*x)
    2538547947162475404 3397047304200218700 score88021_64486_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64486 : nodeFee 88021 28892 64486 = 3397047304200218700 := score88021_64486_3

private theorem score88021_64487_0 : tally (columnRank 64487 88021 28892) 1786 = 70110300575212608 := by
  refine extendCols (columnRank 64487 88021 28892) 0 1786
    (fun i => let x := (i:ℤ); 240*x^4-54260520*x^3+1414125298200*x^2+1414179558960*x)
    0 70110300575212608 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64487_1 : tally (columnRank 64487 88021 28892) 5358 = 542033094389117712 := by
  refine extendPairs (columnRank 64487 88021 28892) 1786 1786
    (fun i => let x := (i:ℤ); 10320*x^4-420367680*x^3+4511962951680*x^2+9077797744794720*x)
    70110300575212608 542033094389117712 score88021_64487_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1786+2*k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2) = 1786-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1786+2*k) = (1786+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1786+2*k+1)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1786+2*k+1) = (1786+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1786 by omega), Nat.cast_sub (show k ≤ 1785 by omega)]
  ring

private theorem score88021_64487_2 : tally (columnRank 64487 88021 28892) 14447 = 2538628606887609300 := by
  refine extendCols (columnRank 64487 88021 28892) 5358 9089
    (fun i => let x := (i:ℤ); 630*x^4-43330140*x^3+614286272610*x^2+10703519565347700*x)
    542033094389117712 2538628606887609300 score88021_64487_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5358+k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5358+k):ℕ)+radius 28892 (5358+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5358+k) = (5358+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64487_3 : tally (columnRank 64487 88021 28892) 28893 = 3397172533770818592 := by
  refine extendCols (columnRank 64487 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51631020*x^3-1231455376350*x^2+13022661266976060*x)
    2538628606887609300 3397172533770818592 score88021_64487_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64487 : nodeFee 88021 28892 64487 = 3397172533770818592 := score88021_64487_3

private theorem score88021_64504_0 : tally (columnRank 64504 88021 28892) 1792 = 70593323356824576 := by
  refine extendCols (columnRank 64504 88021 28892) 0 1792
    (fun i => let x := (i:ℤ); 240*x^4-54264600*x^3+1414663992840*x^2+1414718257680*x)
    0 70593323356824576 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64504_1 : tally (columnRank 64504 88021 28892) 5374 = 545131718965615668 := by
  refine extendPairs (columnRank 64504 88021 28892) 1792 1791
    (fun i => let x := (i:ℤ); 10320*x^4-420349920*x^3+4510246893240*x^2+9108642001834680*x)
    70593323356824576 545131718965615668 score88021_64504_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1792+2*k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1792+2*k):ℕ)+radius 28892 (1792+2*k)-1)+1).toNat/2) = 1791-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1792+2*k) = (1792+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1792+2*k+1)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1792+2*k+1):ℕ)+radius 28892 (1792+2*k+1)-1)+1).toNat/2) = 1791-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1792+2*k+1) = (1792+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1791 by omega)]
  ring

private theorem score88021_64504_2 : tally (columnRank 64504 88021 28892) 14447 = 2540000005022136048 := by
  refine extendCols (columnRank 64504 88021 28892) 5374 9073
    (fun i => let x := (i:ℤ); 630*x^4-43302060*x^3+612581594850*x^2+10728226414796580*x)
    545131718965615668 2540000005022136048 score88021_64504_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5374+k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5374+k):ℕ)+radius 28892 (5374+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5374+k) = (5374+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64504_3 : tally (columnRank 64504 88021 28892) 28893 = 3399301810866117588 := by
  refine extendCols (columnRank 64504 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51643260*x^3-1232026910910*x^2+13031511100993260*x)
    2540000005022136048 3399301810866117588 score88021_64504_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64504 : nodeFee 88021 28892 64504 = 3399301810866117588 := score88021_64504_3

end Atlas71.Physical.Mixed.Numeric
end
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)

structure Stock where
  D : ℕ
  W : ℕ
  S : ℕ
  C : ℕ
  deg : ℕ
  idx : ℕ
  g : ℕ
  nodes : ℕ
  z : ℕ

structure Stock.Verified (x : Stock) : Prop where
  count : (triCount x.D x.W x.W (x.W/2):ℤ) = x.C
  degree : (triDegreeSum x.D x.W x.W (x.W/2):ℤ) = x.deg
  index : (triIndexSum x.D x.W x.W (x.W/2):ℤ) = x.idx
  loss : (pluckerG x.D x.W x.W (x.W/2) (x.D+x.W) 0:ℤ) ≤ x.g
  rank : (triRank x.S x.D x.W x.W (x.W/2):ℤ) = x.nodes
  thin : (thinLoss x.D x.W:ℤ) = x.z

theorem Stock.verify (x : Stock) (G : ℤ) (j : ℕ)
    (ht : table x.D x.W = ⟨x.C,2*(x.deg:ℤ),2*(x.idx:ℤ),G⟩)
    (hs : nodeFee x.D x.W x.S = 12*(x.nodes:ℤ))
    (h : x.W ≤ x.D ∧ 2*j ≤ x.W ∧ x.W+j ≤ x.D ∧ 2*x.W ≤ x.S ∧
      (x.z:ℤ) = x.idx-2*(x.deg:ℤ)+x.D*(x.C:ℤ) ∧
      30*G ≤ 720*(x.g:ℤ)+360*j*(4*(x.deg:ℤ)+2*x.idx+
        (1-(j:ℤ)-2*x.D-2*x.W)*x.C) + ((x.W+j-1:ℕ):ℤ)^5) : x.Verified := by
  obtain ⟨hw,hj,hd,hw',hz,hl⟩ := h
  have hc := table_count x.D x.W
  have hdeg := table_degree hw
  have hidx := table_income x.D x.W
  have hg := Offset.trimmed hw hj hd
  have hr := table_rank hw hw'
  rw [hs] at hr
  rw [ht] at hc hdeg hidx hg
  dsimp only at hc hdeg hidx hg
  have hd' : (triDegreeSum x.D x.W x.W (x.W/2):ℤ) = x.deg := by omega
  have hi' : (triIndexSum x.D x.W x.W (x.W/2):ℤ) = x.idx := by omega
  refine ⟨hc.symm,hd',hi',?_,by omega,?_⟩
  · linarith only [hl,hg]
  rw [thinLoss_eq hw,hd',hi',← hc,hz]

/-- The gain is affine in h. Keep the intercept and derivative explicit. -/
def Stock.bank (x : Stock) (J A B : ℕ) (h : ℤ) : ℤ :=
  36*((A:ℤ)*B*(x.S*178353*(x.C:ℤ)-(131071-h)*x.deg+x.idx-262144*x.nodes) -
       ((A:ℤ)+B)*h*x.g - B*h*((A:ℤ)+x.D)*x.z) +
    (A:ℤ)*B*J*(J+1)*(J+2)*
      (4*262144*((x.S:ℤ)+x.W-x.D)+2*262144-12*(x.S*178353+(x.W:ℤ))+
        12*(131071-h)*x.D-6*(131071-h)*J)

theorem Stock.bank_le {x : Stock} (hx : x.Verified) (J A B h : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hh : 2*h ≤ 131071+h) :
    x.bank J A B h ≤ Mixed.income x.S x.D x.W J (A-1) (B-1) h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold bank Mixed.income balance rebate locBase ambBase
  rw [units,hx.count,hx.degree,hx.index,hx.rank,hx.thin,hc]
  push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
  have hl := mul_le_mul_of_nonneg_left hx.loss (show 0 ≤ 36*((A:ℤ)+B)*h by positivity)
  linarith only [hl]

end Atlas71.Physical.Mixed.Numeric
end

namespace Atlas71.Physical.Mixed.Numeric
def x37000_27107 : Stock := ⟨37000,12145,27107,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8840788993124950,2309124953820168⟩
theorem valid37000_27107 : x37000_27107.Verified := by
  apply Stock.verify x37000_27107 4857088495859617909152 1861
  · exact (stats37000).trans (by decide)
  · exact (score37000_27107).trans (by decide)
  · decide
def x37000_27115 : Stock := ⟨37000,12145,27115,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8846992472223644,2309124953820168⟩
theorem valid37000_27115 : x37000_27115.Verified := by
  apply Stock.verify x37000_27115 4857088495859617909152 1861
  · exact (stats37000).trans (by decide)
  · exact (score37000_27115).trans (by decide)
  · decide
def x52000_38096 : Stock := ⟨52000,17068,38096,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34483557803381295,9006844381004145⟩
theorem valid52000_38096 : x52000_38096.Verified := by
  apply Stock.verify x52000_38096 26625647151426873586656 2616
  · exact (stats52000).trans (by decide)
  · exact (score52000_38096).trans (by decide)
  · decide
def x52000_38097 : Stock := ⟨52000,17068,38097,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34485709593299370,9006844381004145⟩
theorem valid52000_38097 : x52000_38097.Verified := by
  apply Stock.verify x52000_38097 26625647151426873586656 2616
  · exact (stats52000).trans (by decide)
  · exact (score52000_38097).trans (by decide)
  · decide
def x52000_38107 : Stock := ⟨52000,17068,38107,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34507231406936589,9006844381004145⟩
theorem valid52000_38107 : x52000_38107.Verified := by
  apply Stock.verify x52000_38107 26625647151426873586656 2616
  · exact (stats52000).trans (by decide)
  · exact (score52000_38107).trans (by decide)
  · decide
def x75000_54946 : Stock := ⟨75000,24618,54946,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149218572378791620,38977331924889820⟩
theorem valid75000_54946 : x75000_54946.Verified := by
  apply Stock.verify x75000_54946 166175507773391827827696 3772
  · exact (stats75000).trans (by decide)
  · exact (score75000_54946).trans (by decide)
  · decide
def x75000_54947 : Stock := ⟨75000,24618,54947,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149225028286491209,38977331924889820⟩
theorem valid75000_54947 : x75000_54947.Verified := by
  apply Stock.verify x75000_54947 166175507773391827827696 3772
  · exact (stats75000).trans (by decide)
  · exact (score75000_54947).trans (by decide)
  · decide
def x75000_54962 : Stock := ⟨75000,24618,54962,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149321884668405504,38977331924889820⟩
theorem valid75000_54962 : x75000_54962.Verified := by
  apply Stock.verify x75000_54962 166175507773391827827696 3772
  · exact (stats75000).trans (by decide)
  · exact (score75000_54962).trans (by decide)
  · decide
def x88021_64486 : Stock := ⟨88021,28892,64486,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283087275350018225,73943983647320536⟩
theorem valid88021_64486 : x88021_64486.Verified := by
  apply Stock.verify x88021_64486 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64486).trans (by decide)
  · decide
def x88021_64487 : Stock := ⟨88021,28892,64487,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283097711147568216,73943983647320536⟩
theorem valid88021_64487 : x88021_64487.Verified := by
  apply Stock.verify x88021_64487 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64487).trans (by decide)
  · decide
def x88021_64504 : Stock := ⟨88021,28892,64504,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283275150905509799,73943983647320536⟩
theorem valid88021_64504 : x88021_64504.Verified := by
  apply Stock.verify x88021_64504 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64504).trans (by decide)
  · decide
end Atlas71.Physical.Mixed.Numeric

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
namespace Iris71.Geo.Radial.Quintic
open Finset
def loop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loop f n+f n
def blocks (f : ℕ → ℕ) (n : ℕ) :=
  loop (fun j => loop (fun i => f (256*j+i)) 256) (n/256) +
    loop (fun i => f (256*(n/256)+i)) (n%256)
theorem loop_eq (f : ℕ → ℕ) (n : ℕ) : loop f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [loop]
  | succ n h => rw [loop,h,sum_range_succ]
theorem blocks_eq (f : ℕ → ℕ) (n : ℕ) : blocks f n = ∑ i ∈ range n, f i := by
  have ht (j : ℕ) :
      loop (fun j => loop (fun i => f (256*j+i)) 256) j = ∑ i ∈ range (256*j), f i := by
    induction j with
    | zero => simp [loop]
    | succ j h => rw [loop,h,loop_eq,Nat.mul_succ,sum_range_add]
  rw [blocks,ht,loop_eq,← sum_range_add,Nat.div_add_mod]
def drift (D W A B x a b n : ℕ) :=
  blocks (fun i => jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1))) n
def depthTail (D W : ℕ) :=
  blocks (fun j => jets6 (D+1-(j+1)) (W+1-2*(j+1))) (min D (W/2))
end Iris71.Geo.Radial.Quintic
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47284+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.p.c+3*(h-r.lo)
  6*1024^2*r.x.bank r.J r.A r.p.B h -
    36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < 5*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47284+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+2900*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5460 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178353+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin r.lo ∧ 0 < r.margin r.p.top
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.Audit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁⟩ := ok.ready
  have hl : (r.lo:ℤ) ≤ h := by exact_mod_cast low
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : (r.lo:ℤ) < r.p.top := by exact_mod_cast hlt
  have hm := interpolate r r.lo r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-r.lo)*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Quintic
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.p.c+3*(h-r.lo) ∧
    tangent h m*r.p.c ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.p.c+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
    (by omega),hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Quintic.Book
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.high
  have hs := Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  linarith only [hh,hx,hs]

theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  exact ok.audit.receipt hv (within ok w) (cash ok w)

end Iris71.Geo.Radial.Quintic.Book
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Iris71.Geo.Radial.Quintic.Catalog

/-- A row of the price table, on an inclusive range of tags. -/
def Row (l t s k f A B x y : ℕ) : Prop :=
  ∀ a b, A ≤ a → a ≤ B → x ≤ b → b ≤ y →
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=f ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem Row.single {r : Book} (ok : r.Checked) :
    Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi :=
  fun _ _ ha ha' hb hb' => ⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable {l t s k f A B x y : ℕ}

theorem Row.extend (m : ℕ) (u : Row l t s k f A B x m) (v : Row l t s k f A B (m+1) y) :
    Row l t s k f A B x y := by
  intro a b ha ha' hb hb'
  rcases le_or_gt b m with h|h
  · exact u a b ha ha' hb h
  · exact v a b ha ha' h hb'

def Column (l t s k f A B : ℕ) : Prop :=
  Row l t s k f A B 1 80 ∧ Row l t s k 1050 A B 81 100

def charge (peak : Bool) (a b : ℕ) : ℕ :=
  if 80 < b then 1050 else
  if a ≤ 900 then (if peak then 805 else 785) else
  if a ≤ 3000 then (if peak then 840 else 830) else
  if a ≤ 6000 then (if peak then 889 else 870) else
  (if peak then 970 else 960)

def Lane (l t s k : ℕ) (peak : Bool) : Prop :=
  Column l t s k (if peak then 805 else 785) 1 900 ∧
  Column l t s k (if peak then 840 else 830) 901 3000 ∧
  Column l t s k (if peak then 889 else 870) 3001 6000 ∧
  Column l t s k (if peak then 970 else 960) 6001 11000

theorem Column.find (c : Column l t s k f A B) {a b : ℕ} (ha : A ≤ a) (ha' : a ≤ B)
    (hb : 0 < b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=(if 80 < b then 1050 else f) ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  split
  · exact c.2 a b ha ha' (by omega) hb'
  · exact c.1 a b ha ha' hb (by omega)

theorem Lane.find {peak : Bool} (u : Lane l t s k peak) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 0 < b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=charge peak a b ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold charge
  by_cases h : a ≤ 900
  · simp only [if_pos h]
    exact Column.find u.1 ha h hb hb'
  simp only [if_neg h]
  by_cases j : a ≤ 3000
  · simp only [if_pos j]
    exact Column.find u.2.1 (by omega) j hb hb'
  simp only [if_neg j]
  by_cases k' : a ≤ 6000
  · simp only [if_pos k']
    exact Column.find u.2.2.1 (by omega) k' hb hb'
  simp only [if_neg k']
  exact Column.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Catalog
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 5*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
      (income S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨U,u⟩ := obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
    (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _ => bundle_box F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ h) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Quintic
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
theorem subset_of_receipt (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Quintic
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ} {peak : Bool}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem Lane.price (u : Lane l t j k peak)
    (hl : l ≤ h) (hu : h ≤ t) (hm : j ≤ m) (hm' : m ≤ h) (hk : 3*k+m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < charge peak (planeA F) (planeB F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  unfold rate
  gcongr

/-- All five bands use the same lift for all exceptional components. -/
structure Schedule : Prop where
  high : Lane 970 999 908 0 true
  mid : Lane 970 999 820 21 false
  low : Lane 970 999 0 50 false
  up : Lane 1000 1467 0 0 false
  top : Lane 1468 5460 0 0 false

def mainBand (h m : ℕ) : Bool := decide (h ≤ 999 ∧ 908 ≤ m)

theorem Schedule.price (u : Schedule)
    (hl : 970 ≤ h) (hu : h ≤ 5460) (hm : m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < charge (mainBand h m) (planeA F) (planeB F)*100000000000000 := by
  have aux {l t j k : ℕ} {p : Bool} (v : Lane l t j k p) (e : mainBand h m = p)
      (hl' : l ≤ h) (hu' : h ≤ t) (hm' : j ≤ m) (hk : 3*k+m ≤ h) :
      Γ.card < charge (mainBand h m) (planeA F) (planeB F)*100000000000000 := by
    rw [e]
    exact v.price hl' hu' hm' hm hk hx hy ha ha' hb hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
  unfold mainBand at aux ⊢
  by_cases h₀ : h ≤ 999
  · by_cases h₁ : 908 ≤ m
    · apply aux u.high <;> (try simp only [decide_eq_true_eq]) <;> omega
    by_cases h₂ : 820 ≤ m
    · apply aux u.mid <;> (try simp only [decide_eq_false_iff_not]) <;> omega
    apply aux u.low <;> (try simp only [decide_eq_false_iff_not]) <;> omega
  by_cases h₃ : h ≤ 1467
  · apply aux u.up <;> (try simp only [decide_eq_false_iff_not]) <;> omega
  apply aux u.top <;> (try simp only [decide_eq_false_iff_not]) <;> omega
end Iris71.Geo.Radial.Quintic.Catalog
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem weight_rate (h : ℕ) : weight72 h = rate p7000 h := by
  unfold weight72 rate
  norm_num [p7000]
  <;> ring

theorem weight_ceiling (hu : h ≤ 5460) : weight72 h * 35 ≤ 1/100 := by
  have hx : (h:ℚ) ≤ 5460 := by exact_mod_cast hu
  unfold weight72
  norm_num [p7000]
  linarith

def Price5 (g : Decoders) (s : K) (U₀ : Finset K) (h m : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {Γ : Finset K} {d : ℕ},
    Γ ⊆ U₀ → planeX F = 5 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 100 → On g s P Γ →
    PlaneLaw P F d → InGraph P F H → TwoLight P →
    Γ.card < charge (mainBand h m) (planeA F) (planeB F)*100000000000000

theorem Schedule.components (u : Schedule)
    (hl : 970 ≤ h) (hu : h ≤ 5460) (hm : m ≤ h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Price5 g s U₀ h m := by
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  exact u.price hl hu hm hx hy ha ha' hb hb' on₀ (samples72 ch agree he hl hu hs)
    (weight_nn72 h) (weight_ceiling hu) hs ch agree he lif law graph light (weight_rate h).le

/-- A common motion index governs the prices of all components of the chord. -/
theorem Schedule.chord (u : Schedule)
    (hl : 970 ≤ h) (hu : h ≤ 5460)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) :
    ∃ m ≤ h, Price5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,lif⟩ := Mixed7112.simultaneous ch (show 951 ≤ h by omega) (by omega) hu
  exact ⟨m,hm,u.components hl hu hm ch agree he lif,lif⟩
end Iris71.Geo.Radial.Quintic.Catalog
end
end
end AgMerge_QuinticSupply

section AgMerge_QuinticBooks0
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Quintic.Catalog
open Atlas71.Physical.Mixed.Numeric
theorem tail88021 : depthTail 88021 28892 = 443663901883923216 := by decide +kernel
theorem drift0 : drift 88021 28892 2091702233 580000 5 1 1 17605 = 613454255594694595940557515229416 := by decide +kernel
theorem drift1 : drift 88021 28892 2091702233 555000 5 1 2 17605 = 582257112163039076031075315938832 := by decide +kernel
theorem drift2 : drift 88021 28892 2091702233 530000 5 1 3 17605 = 551059968731383556121593116648248 := by decide +kernel
theorem drift3 : drift 88021 28892 2091702233 525000 5 1 4 17605 = 541173615350185891281533717837664 := by decide +kernel
theorem drift4 : drift 88021 28892 2091702233 520000 5 1 5 17605 = 531287261968988226441474319027080 := by decide +kernel
theorem drift5 : drift 88021 28892 2091702233 515000 5 1 6 17605 = 521400908587790561601414920216496 := by decide +kernel
theorem drift6 : drift 88021 28892 2091702233 510000 5 1 7 17605 = 511514555206592896761355521405912 := by decide +kernel
theorem drift7 : drift 88021 28892 2091702233 507500 5 1 8 17605 = 504292050581702463804973972655328 := by decide +kernel
theorem drift8 : drift 88021 28892 2091702233 505000 5 1 9 17605 = 497069545956812030848592423904744 := by decide +kernel
theorem drift9 : drift 88021 28892 2091702233 502500 5 1 10 17605 = 489847041331921597892210875154160 := by decide +kernel
theorem drift10 : drift 88021 28892 2091702233 500000 5 1 11 17605 = 482624536707031164935829326403576 := by decide +kernel
theorem drift11 : drift 88021 28892 2091702233 470000 5 1 12 17605 = 446099695762761181258991426992992 := by decide +kernel
theorem drift12 : drift 88021 28892 2091702233 440000 5 1 13 17605 = 409574854818491197582153527582408 := by decide +kernel
theorem drift13 : drift 88021 28892 2091702233 410000 5 1 14 17605 = 373050013874221213905315628171824 := by decide +kernel
theorem drift14 : drift 88021 28892 2091702233 380000 5 1 15 17605 = 336525172929951230228477728761240 := by decide +kernel
theorem drift15 : drift 88021 28892 2091702233 370000 5 1 16 17605 = 321311122036139101621062629830656 := by decide +kernel
theorem drift16 : drift 88021 28892 2091702233 360000 5 1 17 17605 = 306097071142326973013647530900072 := by decide +kernel
theorem drift17 : drift 88021 28892 2091702233 350000 5 1 18 17605 = 290883020248514844406232431969488 := by decide +kernel
theorem drift18 : drift 88021 28892 2091702233 340000 5 1 19 17605 = 275668969354702715798817333038904 := by decide +kernel
theorem drift19 : drift 88021 28892 2091702233 320000 5 1 21 15239 = 245260563246982428538888492067676 := by decide +kernel
theorem drift20 : drift 88021 28892 2091702233 320000 5 1 23 13914 = 236292071077972877020261190045508 := by decide +kernel
theorem drift21 : drift 88021 28892 2091702233 320000 5 1 25 12800 = 227579377225818485423576167392000 := by decide +kernel
theorem drift22 : drift 88021 28892 2091702233 320000 5 1 29 11035 = 211210325742339516753291749928732 := by decide +kernel
theorem drift23 : drift 88021 28892 2091702233 322500 5 1 33 9773 = 198866109484215930841585287992856 := by decide +kernel
theorem drift24 : drift 88021 28892 2091702233 325833 5 1 37 8807 = 188675604396528169552798386749172 := by decide +kernel
theorem drift25 : drift 88021 28892 2091702233 329167 5 1 41 8029 = 179666460460512015943536054029952 := by decide +kernel
theorem drift26 : drift 88021 28892 2091702233 350625 5 1 45 7792 = 187635310810500196895103798397560 := by decide +kernel
theorem drift27 : drift 88021 28892 2091702233 378125 5 1 49 7717 = 201054957427739479960791220565412 := by decide +kernel
theorem drift28 : drift 88021 28892 2091702233 388000 5 1 53 7321 = 199085320901662295971008269645676 := by decide +kernel
theorem drift29 : drift 88021 28892 2091702233 392000 5 1 57 6878 = 192603186579847629940082463381072 := by decide +kernel
theorem drift30 : drift 88021 28892 2091702233 398750 5 1 61 6537 = 188984478298641131411644653018660 := by decide +kernel
theorem drift31 : drift 88021 28892 2091702233 413750 5 1 65 6366 = 192370959706772876545436677013040 := by decide +kernel
theorem drift32 : drift 88021 28892 2091702233 421250 5 1 67 6288 = 194110630145056664632102360565064 := by decide +kernel
theorem drift33 : drift 88021 28892 2091702233 428750 5 1 69 6214 = 195878226084760853214579878005644 := by decide +kernel
theorem drift34 : drift 88021 28892 2091702233 436250 5 1 71 6145 = 197671743202923577745088224308224 := by decide +kernel
theorem drift35 : drift 88021 28892 2091702233 440000 5 1 72 6112 = 198577646227662332575351001846400 := by decide +kernel
theorem drift36 : drift 88021 28892 2091702233 442692 5 1 73 6065 = 198663909076314649012291734523752 := by decide +kernel
theorem drift37 : drift 88021 28892 2091702233 445385 5 1 74 6019 = 198762740743977786809559594847560 := by decide +kernel
theorem drift38 : drift 88021 28892 2091702233 448077 5 1 75 5975 = 198872209699447848961658905861812 := by decide +kernel
theorem drift39 : drift 88021 28892 2091702233 450769 5 1 76 5932 = 198992734391309937876838092587844 := by decide +kernel
theorem drift40 : drift 88021 28892 2091702233 453462 5 1 77 5890 = 199124735224572517723788505388016 := by decide +kernel
theorem drift41 : drift 88021 28892 2091702233 456154 5 1 78 5849 = 199266344235763938495704337848088 := by decide +kernel
theorem drift42 : drift 88021 28892 2091702233 458846 5 1 79 5809 = 199418011626488048360287602916536 := by decide +kernel
theorem drift43 : drift 88021 28892 2091702233 461538 5 1 80 5770 = 199579430689749892497899527910448 := by decide +kernel
theorem drift44 : drift 88021 28892 2091702233 464231 5 1 81 5732 = 199751060423745073443792438490680 := by decide +kernel
theorem drift45 : drift 88021 28892 2091702233 493000 5 1 91 5418 = 203266581256614409825431929722620 := by decide +kernel
def b0 : Book := ⟨Grid.plan0,x88021_64486,4817,2091702233,1,900,970,908,0,805,613454255594694595940557515229416,443663901883923216,422654273192117678443411680⟩
theorem c0 : b0.Checked := ⟨valid88021_64486,Grid.audit0,drift0,tail88021,by decide +kernel⟩
def b1 : Book := ⟨Grid.plan1,x88021_64486,4817,2091702233,1,900,970,908,0,805,582257112163039076031075315938832,443663901883923216,382491145735791567064883160⟩
theorem c1 : b1.Checked := ⟨valid88021_64486,Grid.audit1,drift1,tail88021,by decide +kernel⟩
def b2 : Book := ⟨Grid.plan2,x88021_64486,4817,2091702233,1,900,970,908,0,805,551059968731383556121593116648248,443663901883923216,349968855217212432382429374⟩
theorem c2 : b2.Checked := ⟨valid88021_64486,Grid.audit2,drift2,tail88021,by decide +kernel⟩
def b3 : Book := ⟨Grid.plan3,x88021_64486,4817,2091702233,1,900,970,908,0,805,541173615350185891281533717837664,443663901883923216,341412716195061772212844480⟩
theorem c3 : b3.Checked := ⟨valid88021_64486,Grid.audit3,drift3,tail88021,by decide +kernel⟩
def b4 : Book := ⟨Grid.plan4,x88021_64486,4817,2091702233,1,900,970,908,0,805,531287261968988226441474319027080,443663901883923216,329064864069717906676285848⟩
theorem c4 : b4.Checked := ⟨valid88021_64486,Grid.audit4,drift4,tail88021,by decide +kernel⟩
def b5 : Book := ⟨Grid.plan5,x88021_64486,4817,2091702233,1,900,970,908,0,805,521400908587790561601414920216496,443663901883923216,313407543895974864752313120⟩
theorem c5 : b5.Checked := ⟨valid88021_64486,Grid.audit5,drift5,tail88021,by decide +kernel⟩
def b6 : Book := ⟨Grid.plan6,x88021_64486,4817,2091702233,1,900,970,908,0,805,511514555206592896761355521405912,443663901883923216,305827581732644241982906896⟩
theorem c6 : b6.Checked := ⟨valid88021_64486,Grid.audit6,drift6,tail88021,by decide +kernel⟩
def b7 : Book := ⟨Grid.plan7,x88021_64486,4817,2091702233,1,900,970,908,0,805,504292050581702463804973972655328,443663901883923216,320582466635694147589572232⟩
theorem c7 : b7.Checked := ⟨valid88021_64486,Grid.audit7,drift7,tail88021,by decide +kernel⟩
def b8 : Book := ⟨Grid.plan8,x88021_64486,4817,2091702233,1,900,970,908,0,805,497069545956812030848592423904744,443663901883923216,334526013579787623047106816⟩
theorem c8 : b8.Checked := ⟨valid88021_64486,Grid.audit8,drift8,tail88021,by decide +kernel⟩
def b9 : Book := ⟨Grid.plan9,x88021_64486,4817,2091702233,1,900,970,908,0,805,489847041331921597892210875154160,443663901883923216,345373861834962248116783344⟩
theorem c9 : b9.Checked := ⟨valid88021_64486,Grid.audit9,drift9,tail88021,by decide +kernel⟩
def b10 : Book := ⟨Grid.plan10,x88021_64486,4817,2091702233,1,900,970,908,0,805,482624536707031164935829326403576,443663901883923216,359684519826670462838691480⟩
theorem c10 : b10.Checked := ⟨valid88021_64486,Grid.audit10,drift10,tail88021,by decide +kernel⟩
def b11 : Book := ⟨Grid.plan11,x88021_64486,4817,2091702233,1,900,970,908,0,805,446099695762761181258991426992992,443663901883923216,320072379327371531979191904⟩
theorem c11 : b11.Checked := ⟨valid88021_64486,Grid.audit11,drift11,tail88021,by decide +kernel⟩
def b12 : Book := ⟨Grid.plan12,x88021_64486,4817,2091702233,1,900,970,908,0,805,409574854818491197582153527582408,443663901883923216,287468844583891668314060080⟩
theorem c12 : b12.Checked := ⟨valid88021_64486,Grid.audit12,drift12,tail88021,by decide +kernel⟩
def b13 : Book := ⟨Grid.plan13,x88021_64486,4817,2091702233,1,900,970,908,0,805,373050013874221213905315628171824,443663901883923216,246130787694571861206641600⟩
theorem c13 : b13.Checked := ⟨valid88021_64486,Grid.audit13,drift13,tail88021,by decide +kernel⟩
def b14 : Book := ⟨Grid.plan14,x88021_64486,4817,2091702233,1,900,970,908,0,805,336525172929951230228477728761240,443663901883923216,220184677688860362999066640⟩
theorem c14 : b14.Checked := ⟨valid88021_64486,Grid.audit14,drift14,tail88021,by decide +kernel⟩
def b15 : Book := ⟨Grid.plan15,x88021_64486,4817,2091702233,1,900,970,908,0,805,321311122036139101621062629830656,443663901883923216,212626936914552317721854464⟩
theorem c15 : b15.Checked := ⟨valid88021_64486,Grid.audit15,drift15,tail88021,by decide +kernel⟩
def b16 : Book := ⟨Grid.plan16,x88021_64486,4817,2091702233,1,900,970,908,0,805,306097071142326973013647530900072,443663901883923216,213057858418622779417133888⟩
theorem c16 : b16.Checked := ⟨valid88021_64486,Grid.audit16,drift16,tail88021,by decide +kernel⟩
def b17 : Book := ⟨Grid.plan17,x88021_64486,4817,2091702233,1,900,970,908,0,805,290883020248514844406232431969488,443663901883923216,209623005051469474549391264⟩
theorem c17 : b17.Checked := ⟨valid88021_64486,Grid.audit17,drift17,tail88021,by decide +kernel⟩
def b18 : Book := ⟨Grid.plan18,x88021_64486,4817,2091702233,1,900,970,908,0,805,275668969354702715798817333038904,443663901883923216,203671217171247242375014752⟩
theorem c18 : b18.Checked := ⟨valid88021_64486,Grid.audit18,drift18,tail88021,by decide +kernel⟩
def b19 : Book := ⟨Grid.plan19,x88021_64486,4817,2091702233,1,900,970,908,0,805,245260563246982428538888492067676,443663901883923216,203934908607383370027527076⟩
theorem c19 : b19.Checked := ⟨valid88021_64486,Grid.audit19,drift19,tail88021,by decide +kernel⟩
def b20 : Book := ⟨Grid.plan20,x88021_64486,4817,2091702233,1,900,970,908,0,805,236292071077972877020261190045508,443663901883923216,212521759438462443196717184⟩
theorem c20 : b20.Checked := ⟨valid88021_64486,Grid.audit20,drift20,tail88021,by decide +kernel⟩
def b21 : Book := ⟨Grid.plan21,x88021_64486,4817,2091702233,1,900,970,908,0,805,227579377225818485423576167392000,443663901883923216,227478058909981404601780352⟩
theorem c21 : b21.Checked := ⟨valid88021_64486,Grid.audit21,drift21,tail88021,by decide +kernel⟩
def b22 : Book := ⟨Grid.plan22,x88021_64486,4817,2091702233,1,900,970,908,0,805,211210325742339516753291749928732,443663901883923216,254354343216400951800123648⟩
theorem c22 : b22.Checked := ⟨valid88021_64486,Grid.audit22,drift22,tail88021,by decide +kernel⟩
def b23 : Book := ⟨Grid.plan23,x88021_64486,4817,2091702233,1,900,970,908,0,805,198866109484215930841585287992856,443663901883923216,265271460736015301903538720⟩
theorem c23 : b23.Checked := ⟨valid88021_64486,Grid.audit23,drift23,tail88021,by decide +kernel⟩
def b24 : Book := ⟨Grid.plan24,x88021_64486,4817,2091702233,1,900,970,908,0,805,188675604396528169552798386749172,443663901883923216,295694886881580106961572056⟩
theorem c24 : b24.Checked := ⟨valid88021_64486,Grid.audit24,drift24,tail88021,by decide +kernel⟩
def b25 : Book := ⟨Grid.plan25,x88021_64486,4817,2091702233,1,900,970,908,0,805,179666460460512015943536054029952,443663901883923216,311266995099934212145547328⟩
theorem c25 : b25.Checked := ⟨valid88021_64486,Grid.audit25,drift25,tail88021,by decide +kernel⟩
def b26 : Book := ⟨Grid.plan26,x88021_64486,4817,2091702233,1,900,970,908,0,805,187635310810500196895103798397560,443663901883923216,328075404907379207322439104⟩
theorem c26 : b26.Checked := ⟨valid88021_64486,Grid.audit26,drift26,tail88021,by decide +kernel⟩
def b27 : Book := ⟨Grid.plan27,x88021_64486,4817,2091702233,1,900,970,908,0,805,201054957427739479960791220565412,443663901883923216,348293779543316041011005688⟩
theorem c27 : b27.Checked := ⟨valid88021_64486,Grid.audit27,drift27,tail88021,by decide +kernel⟩
def b28 : Book := ⟨Grid.plan28,x88021_64486,4817,2091702233,1,900,970,908,0,805,199085320901662295971008269645676,443663901883923216,355598406205050103063644672⟩
theorem c28 : b28.Checked := ⟨valid88021_64486,Grid.audit28,drift28,tail88021,by decide +kernel⟩
def b29 : Book := ⟨Grid.plan29,x88021_64486,4817,2091702233,1,900,970,908,0,805,192603186579847629940082463381072,443663901883923216,388263654013999015153830720⟩
theorem c29 : b29.Checked := ⟨valid88021_64486,Grid.audit29,drift29,tail88021,by decide +kernel⟩
def b30 : Book := ⟨Grid.plan30,x88021_64486,4817,2091702233,1,900,970,908,0,805,188984478298641131411644653018660,443663901883923216,410288973755981394396897792⟩
theorem c30 : b30.Checked := ⟨valid88021_64486,Grid.audit30,drift30,tail88021,by decide +kernel⟩
def b31 : Book := ⟨Grid.plan31,x88021_64486,4817,2091702233,1,900,970,908,0,805,192370959706772876545436677013040,443663901883923216,425762217710340957526929312⟩
theorem c31 : b31.Checked := ⟨valid88021_64486,Grid.audit31,drift31,tail88021,by decide +kernel⟩
def b32 : Book := ⟨Grid.plan32,x88021_64486,4817,2091702233,1,900,970,908,0,805,194110630145056664632102360565064,443663901883923216,418239907565817353205473536⟩
theorem c32 : b32.Checked := ⟨valid88021_64486,Grid.audit32,drift32,tail88021,by decide +kernel⟩
def b33 : Book := ⟨Grid.plan33,x88021_64486,4817,2091702233,1,900,970,908,0,805,195878226084760853214579878005644,443663901883923216,431234199647143796004545024⟩
theorem c33 : b33.Checked := ⟨valid88021_64486,Grid.audit33,drift33,tail88021,by decide +kernel⟩
def b34 : Book := ⟨Grid.plan34,x88021_64486,4817,2091702233,1,900,970,908,0,805,197671743202923577745088224308224,443663901883923216,431905042568635701849632912⟩
theorem c34 : b34.Checked := ⟨valid88021_64486,Grid.audit34,drift34,tail88021,by decide +kernel⟩
def b35 : Book := ⟨Grid.plan35,x88021_64486,4817,2091702233,1,900,970,908,0,805,198577646227662332575351001846400,443663901883923216,438276261518523382993092992⟩
theorem c35 : b35.Checked := ⟨valid88021_64486,Grid.audit35,drift35,tail88021,by decide +kernel⟩
def b36 : Book := ⟨Grid.plan36,x88021_64486,4817,2091702233,1,900,970,908,0,805,198663909076314649012291734523752,443663901883923216,442031420625152232811780248⟩
theorem c36 : b36.Checked := ⟨valid88021_64486,Grid.audit36,drift36,tail88021,by decide +kernel⟩
def b37 : Book := ⟨Grid.plan37,x88021_64486,4817,2091702233,1,900,970,908,0,805,198762740743977786809559594847560,443663901883923216,434991854079169535004502640⟩
theorem c37 : b37.Checked := ⟨valid88021_64486,Grid.audit37,drift37,tail88021,by decide +kernel⟩
def b38 : Book := ⟨Grid.plan38,x88021_64486,4817,2091702233,1,900,970,908,0,805,198872209699447848961658905861812,443663901883923216,432750617394609226999472400⟩
theorem c38 : b38.Checked := ⟨valid88021_64486,Grid.audit38,drift38,tail88021,by decide +kernel⟩
def b39 : Book := ⟨Grid.plan39,x88021_64486,4817,2091702233,1,900,970,908,0,805,198992734391309937876838092587844,443663901883923216,437861220590695099738858784⟩
theorem c39 : b39.Checked := ⟨valid88021_64486,Grid.audit39,drift39,tail88021,by decide +kernel⟩
def b40 : Book := ⟨Grid.plan40,x88021_64486,4817,2091702233,1,900,970,908,0,805,199124735224572517723788505388016,443663901883923216,433530014037040196626471584⟩
theorem c40 : b40.Checked := ⟨valid88021_64486,Grid.audit40,drift40,tail88021,by decide +kernel⟩
def b41 : Book := ⟨Grid.plan41,x88021_64486,4817,2091702233,1,900,970,908,0,805,199266344235763938495704337848088,443663901883923216,438518021807072826343422240⟩
theorem c41 : b41.Checked := ⟨valid88021_64486,Grid.audit41,drift41,tail88021,by decide +kernel⟩
def b42 : Book := ⟨Grid.plan42,x88021_64486,4817,2091702233,1,900,970,908,0,805,199418011626488048360287602916536,443663901883923216,429976317331900200267580912⟩
theorem c42 : b42.Checked := ⟨valid88021_64486,Grid.audit42,drift42,tail88021,by decide +kernel⟩
def b43 : Book := ⟨Grid.plan43,x88021_64486,4817,2091702233,1,900,970,908,0,805,199579430689749892497899527910448,443663901883923216,434872003871181621773330928⟩
theorem c43 : b43.Checked := ⟨valid88021_64486,Grid.audit43,drift43,tail88021,by decide +kernel⟩
def b44 : Book := ⟨Grid.plan44,x88021_64486,4817,2091702233,1,900,970,908,0,1050,199751060423745073443792438490680,443663901883923216,436096828306853234237780224⟩
theorem c44 : b44.Checked := ⟨valid88021_64486,Grid.audit44,drift44,tail88021,by decide +kernel⟩
def b45 : Book := ⟨Grid.plan45,x88021_64486,4817,2091702233,1,900,970,908,0,1050,203266581256614409825431929722620,443663901883923216,440648010812703076141866912⟩
theorem c45 : b45.Checked := ⟨valid88021_64486,Grid.audit45,drift45,tail88021,by decide +kernel⟩
theorem col0_0 : Column 970 999 908 0 805 1 900 :=
  ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c0) (Row.single c1)) (Row.extend 3 (Row.single c2) (Row.extend 4 (Row.single c3) (Row.single c4)))) (Row.extend 8 (Row.extend 6 (Row.single c5) (Row.extend 7 (Row.single c6) (Row.single c7))) (Row.extend 9 (Row.single c8) (Row.extend 10 (Row.single c9) (Row.single c10))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c11) (Row.single c12)) (Row.extend 14 (Row.single c13) (Row.extend 15 (Row.single c14) (Row.single c15)))) (Row.extend 20 (Row.extend 17 (Row.single c16) (Row.extend 18 (Row.single c17) (Row.single c18))) (Row.extend 22 (Row.single c19) (Row.extend 24 (Row.single c20) (Row.single c21)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c22) (Row.single c23)) (Row.extend 40 (Row.single c24) (Row.extend 44 (Row.single c25) (Row.single c26)))) (Row.extend 60 (Row.extend 52 (Row.single c27) (Row.extend 56 (Row.single c28) (Row.single c29))) (Row.extend 64 (Row.single c30) (Row.extend 66 (Row.single c31) (Row.single c32))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c33) (Row.single c34)) (Row.extend 72 (Row.single c35) (Row.extend 73 (Row.single c36) (Row.single c37)))) (Row.extend 77 (Row.extend 75 (Row.single c38) (Row.extend 76 (Row.single c39) (Row.single c40))) (Row.extend 78 (Row.single c41) (Row.extend 79 (Row.single c42) (Row.single c43))))))),
   (Row.extend 90 (Row.single c44) (Row.single c45))⟩
def b128 : Book := ⟨Grid.plan128,x88021_64486,4817,2091702233,1,900,970,820,21,785,613454255594694595940557515229416,443663901883923216,474808157351786453463824888⟩
theorem c128 : b128.Checked := ⟨valid88021_64486,Grid.audit128,drift0,tail88021,by decide +kernel⟩
def b129 : Book := ⟨Grid.plan129,x88021_64486,4817,2091702233,1,900,970,820,21,785,582257112163039076031075315938832,443663901883923216,437512095150589954194155744⟩
theorem c129 : b129.Checked := ⟨valid88021_64486,Grid.audit129,drift1,tail88021,by decide +kernel⟩
def b130 : Book := ⟨Grid.plan130,x88021_64486,4817,2091702233,1,900,970,820,21,785,551059968731383556121593116648248,443663901883923216,403215997314149822290613076⟩
theorem c130 : b130.Checked := ⟨valid88021_64486,Grid.audit130,drift2,tail88021,by decide +kernel⟩
def b131 : Book := ⟨Grid.plan131,x88021_64486,4817,2091702233,1,900,970,820,21,785,541173615350185891281533717837664,443663901883923216,395098339883300979947465824⟩
theorem c131 : b131.Checked := ⟨valid88021_64486,Grid.audit131,drift3,tail88021,by decide +kernel⟩
def b132 : Book := ⟨Grid.plan132,x88021_64486,4817,2091702233,1,900,970,820,21,785,531287261968988226441474319027080,443663901883923216,378551520129807912006035740⟩
theorem c132 : b132.Checked := ⟨valid88021_64486,Grid.audit132,drift4,tail88021,by decide +kernel⟩
def b133 : Book := ⟨Grid.plan133,x88021_64486,4817,2091702233,1,900,970,820,21,785,521400908587790561601414920216496,443663901883923216,362477414243166479864661792⟩
theorem c133 : b133.Checked := ⟨valid88021_64486,Grid.audit133,drift5,tail88021,by decide +kernel⟩
def b134 : Book := ⟨Grid.plan134,x88021_64486,4817,2091702233,1,900,970,820,21,785,511514555206592896761355521405912,443663901883923216,355147457771495021903669660⟩
theorem c134 : b134.Checked := ⟨valid88021_64486,Grid.audit134,drift6,tail88021,by decide +kernel⟩
def b135 : Book := ⟨Grid.plan135,x88021_64486,4817,2091702233,1,900,970,820,21,785,504292050581702463804973972655328,443663901883923216,367576922052825982467687360⟩
theorem c135 : b135.Checked := ⟨valid88021_64486,Grid.audit135,drift7,tail88021,by decide +kernel⟩
def b136 : Book := ⟨Grid.plan136,x88021_64486,4817,2091702233,1,900,970,820,21,785,497069545956812030848592423904744,443663901883923216,380243744899425035206428792⟩
theorem c136 : b136.Checked := ⟨valid88021_64486,Grid.audit136,drift8,tail88021,by decide +kernel⟩
def b137 : Book := ⟨Grid.plan137,x88021_64486,4817,2091702233,1,900,970,820,21,785,489847041331921597892210875154160,443663901883923216,393163266737492064378636592⟩
theorem c137 : b137.Checked := ⟨valid88021_64486,Grid.audit137,drift9,tail88021,by decide +kernel⟩
def b138 : Book := ⟨Grid.plan138,x88021_64486,4817,2091702233,1,900,970,820,21,785,482624536707031164935829326403576,443663901883923216,406332661255993961480138868⟩
theorem c138 : b138.Checked := ⟨valid88021_64486,Grid.audit138,drift10,tail88021,by decide +kernel⟩
def b139 : Book := ⟨Grid.plan139,x88021_64486,4817,2091702233,1,900,970,820,21,785,446099695762761181258991426992992,443663901883923216,367482521622685075765890944⟩
theorem c139 : b139.Checked := ⟨valid88021_64486,Grid.audit139,drift11,tail88021,by decide +kernel⟩
def b140 : Book := ⟨Grid.plan140,x88021_64486,4817,2091702233,1,900,970,820,21,785,409574854818491197582153527582408,443663901883923216,325934724739955573617077408⟩
theorem c140 : b140.Checked := ⟨valid88021_64486,Grid.audit140,drift12,tail88021,by decide +kernel⟩
def b141 : Book := ⟨Grid.plan141,x88021_64486,4817,2091702233,1,900,970,820,21,785,373050013874221213905315628171824,443663901883923216,289785692750373188397705336⟩
theorem c141 : b141.Checked := ⟨valid88021_64486,Grid.audit141,drift13,tail88021,by decide +kernel⟩
def b142 : Book := ⟨Grid.plan142,x88021_64486,4817,2091702233,1,900,970,820,21,785,336525172929951230228477728761240,443663901883923216,255693182649845986663456296⟩
theorem c142 : b142.Checked := ⟨valid88021_64486,Grid.audit142,drift14,tail88021,by decide +kernel⟩
def b143 : Book := ⟨Grid.plan143,x88021_64486,4817,2091702233,1,900,970,820,21,785,321311122036139101621062629830656,443663901883923216,247635387822964219496724608⟩
theorem c143 : b143.Checked := ⟨valid88021_64486,Grid.audit143,drift15,tail88021,by decide +kernel⟩
def b144 : Book := ⟨Grid.plan144,x88021_64486,4817,2091702233,1,900,970,820,21,785,306097071142326973013647530900072,443663901883923216,240004674213293519758943584⟩
theorem c144 : b144.Checked := ⟨valid88021_64486,Grid.audit144,drift16,tail88021,by decide +kernel⟩
def b145 : Book := ⟨Grid.plan145,x88021_64486,4817,2091702233,1,900,970,820,21,785,290883020248514844406232431969488,443663901883923216,232786115605506532911583632⟩
theorem c145 : b145.Checked := ⟨valid88021_64486,Grid.audit145,drift17,tail88021,by decide +kernel⟩
def b146 : Book := ⟨Grid.plan146,x88021_64486,4817,2091702233,1,900,970,820,21,785,275668969354702715798817333038904,443663901883923216,238859292474272885460962144⟩
theorem c146 : b146.Checked := ⟨valid88021_64486,Grid.audit146,drift18,tail88021,by decide +kernel⟩
def b147 : Book := ⟨Grid.plan147,x88021_64486,4817,2091702233,1,900,970,820,21,785,245260563246982428538888492067676,443663901883923216,234375753990804391795455600⟩
theorem c147 : b147.Checked := ⟨valid88021_64486,Grid.audit147,drift19,tail88021,by decide +kernel⟩
def b148 : Book := ⟨Grid.plan148,x88021_64486,4817,2091702233,1,900,970,820,21,785,236292071077972877020261190045508,443663901883923216,240284689002832152612959424⟩
theorem c148 : b148.Checked := ⟨valid88021_64486,Grid.audit148,drift20,tail88021,by decide +kernel⟩
def b149 : Book := ⟨Grid.plan149,x88021_64486,4817,2091702233,1,900,970,820,21,785,227579377225818485423576167392000,443663901883923216,252912947808651455944929280⟩
theorem c149 : b149.Checked := ⟨valid88021_64486,Grid.audit149,drift21,tail88021,by decide +kernel⟩
def b150 : Book := ⟨Grid.plan150,x88021_64486,4817,2091702233,1,900,970,820,21,785,211210325742339516753291749928732,443663901883923216,277418865049962023423546880⟩
theorem c150 : b150.Checked := ⟨valid88021_64486,Grid.audit150,drift22,tail88021,by decide +kernel⟩
def b151 : Book := ⟨Grid.plan151,x88021_64486,4817,2091702233,1,900,970,820,21,785,198866109484215930841585287992856,443663901883923216,289355630627365226681196224⟩
theorem c151 : b151.Checked := ⟨valid88021_64486,Grid.audit151,drift23,tail88021,by decide +kernel⟩
def b152 : Book := ⟨Grid.plan152,x88021_64486,4817,2091702233,1,900,970,820,21,785,188675604396528169552798386749172,443663901883923216,307029244723657498598755752⟩
theorem c152 : b152.Checked := ⟨valid88021_64486,Grid.audit152,drift24,tail88021,by decide +kernel⟩
def b153 : Book := ⟨Grid.plan153,x88021_64486,4817,2091702233,1,900,970,820,21,785,179666460460512015943536054029952,443663901883923216,323460976906228101061807560⟩
theorem c153 : b153.Checked := ⟨valid88021_64486,Grid.audit153,drift25,tail88021,by decide +kernel⟩
def b154 : Book := ⟨Grid.plan154,x88021_64486,4817,2091702233,1,900,970,820,21,785,187635310810500196895103798397560,443663901883923216,341377152524656366775219976⟩
theorem c154 : b154.Checked := ⟨valid88021_64486,Grid.audit154,drift26,tail88021,by decide +kernel⟩
def b155 : Book := ⟨Grid.plan155,x88021_64486,4817,2091702233,1,900,970,820,21,785,201054957427739479960791220565412,443663901883923216,362995075623870134813823840⟩
theorem c155 : b155.Checked := ⟨valid88021_64486,Grid.audit155,drift27,tail88021,by decide +kernel⟩
def b156 : Book := ⟨Grid.plan156,x88021_64486,4817,2091702233,1,900,970,820,21,785,199085320901662295971008269645676,443663901883923216,389125085408378334767066112⟩
theorem c156 : b156.Checked := ⟨valid88021_64486,Grid.audit156,drift28,tail88021,by decide +kernel⟩
def b157 : Book := ⟨Grid.plan157,x88021_64486,4817,2091702233,1,900,970,820,21,785,192603186579847629940082463381072,443663901883923216,424273816941847373746299264⟩
theorem c157 : b157.Checked := ⟨valid88021_64486,Grid.audit157,drift29,tail88021,by decide +kernel⟩
def b158 : Book := ⟨Grid.plan158,x88021_64486,4817,2091702233,1,900,970,820,21,785,188984478298641131411644653018660,443663901883923216,441187800970500198881838720⟩
theorem c158 : b158.Checked := ⟨valid88021_64486,Grid.audit158,drift30,tail88021,by decide +kernel⟩
def b159 : Book := ⟨Grid.plan159,x88021_64486,4817,2091702233,1,900,970,820,21,785,192370959706772876545436677013040,443663901883923216,464993687237640511554673440⟩
theorem c159 : b159.Checked := ⟨valid88021_64486,Grid.audit159,drift31,tail88021,by decide +kernel⟩
def b160 : Book := ⟨Grid.plan160,x88021_64486,4817,2091702233,1,900,970,820,21,785,194110630145056664632102360565064,443663901883923216,450443216491783506842735232⟩
theorem c160 : b160.Checked := ⟨valid88021_64486,Grid.audit160,drift32,tail88021,by decide +kernel⟩
def b161 : Book := ⟨Grid.plan161,x88021_64486,4817,2091702233,1,900,970,820,21,785,195878226084760853214579878005644,443663901883923216,464499773591834700834976128⟩
theorem c161 : b161.Checked := ⟨valid88021_64486,Grid.audit161,drift33,tail88021,by decide +kernel⟩
def b162 : Book := ⟨Grid.plan162,x88021_64486,4817,2091702233,1,900,970,820,21,785,197671743202923577745088224308224,443663901883923216,465428379255332639299014288⟩
theorem c162 : b162.Checked := ⟨valid88021_64486,Grid.audit162,drift34,tail88021,by decide +kernel⟩
def b163 : Book := ⟨Grid.plan163,x88021_64486,4817,2091702233,1,900,970,820,21,785,198577646227662332575351001846400,443663901883923216,472322023679035889095175424⟩
theorem c163 : b163.Checked := ⟨valid88021_64486,Grid.audit163,drift35,tail88021,by decide +kernel⟩
def b164 : Book := ⟨Grid.plan164,x88021_64486,4817,2091702233,1,900,970,820,21,785,198663909076314649012291734523752,443663901883923216,478267952134293798287162088⟩
theorem c164 : b164.Checked := ⟨valid88021_64486,Grid.audit164,drift36,tail88021,by decide +kernel⟩
def b165 : Book := ⟨Grid.plan165,x88021_64486,4817,2091702233,1,900,970,820,21,785,198762740743977786809559594847560,443663901883923216,484091060750210917495968288⟩
theorem c165 : b165.Checked := ⟨valid88021_64486,Grid.audit165,drift37,tail88021,by decide +kernel⟩
def b166 : Book := ⟨Grid.plan166,x88021_64486,4817,2091702233,1,900,970,820,21,785,198872209699447848961658905861812,443663901883923216,466834104586565856214219488⟩
theorem c166 : b166.Checked := ⟨valid88021_64486,Grid.audit166,drift38,tail88021,by decide +kernel⟩
def b167 : Book := ⟨Grid.plan167,x88021_64486,4817,2091702233,1,900,970,820,21,785,198992734391309937876838092587844,443663901883923216,472471602529075816580997888⟩
theorem c167 : b167.Checked := ⟨valid88021_64486,Grid.audit167,drift39,tail88021,by decide +kernel⟩
def b168 : Book := ⟨Grid.plan168,x88021_64486,4817,2091702233,1,900,970,820,21,785,199124735224572517723788505388016,443663901883923216,478037085601498047637771584⟩
theorem c168 : b168.Checked := ⟨valid88021_64486,Grid.audit168,drift40,tail88021,by decide +kernel⟩
def b169 : Book := ⟨Grid.plan169,x88021_64486,4817,2091702233,1,900,970,820,21,785,199266344235763938495704337848088,443663901883923216,482285988225302293487826960⟩
theorem c169 : b169.Checked := ⟨valid88021_64486,Grid.audit169,drift41,tail88021,by decide +kernel⟩
def b170 : Book := ⟨Grid.plan170,x88021_64486,4817,2091702233,1,900,970,820,21,785,199418011626488048360287602916536,443663901883923216,465941037840336555666257184⟩
theorem c170 : b170.Checked := ⟨valid88021_64486,Grid.audit170,drift42,tail88021,by decide +kernel⟩
def b171 : Book := ⟨Grid.plan171,x88021_64486,4817,2091702233,1,900,970,820,21,785,199579430689749892497899527910448,443663901883923216,471218980810838366664601568⟩
theorem c171 : b171.Checked := ⟨valid88021_64486,Grid.audit171,drift43,tail88021,by decide +kernel⟩
def b172 : Book := ⟨Grid.plan172,x88021_64486,4817,2091702233,1,900,970,820,21,1050,199751060423745073443792438490680,443663901883923216,437216749905257292969725888⟩
theorem c172 : b172.Checked := ⟨valid88021_64486,Grid.audit172,drift44,tail88021,by decide +kernel⟩
def b173 : Book := ⟨Grid.plan173,x88021_64486,4817,2091702233,1,900,970,820,21,1050,203266581256614409825431929722620,443663901883923216,479585700536561139887394560⟩
theorem c173 : b173.Checked := ⟨valid88021_64486,Grid.audit173,drift45,tail88021,by decide +kernel⟩
theorem col0_1 : Column 970 999 820 21 785 1 900 :=
  ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c128) (Row.single c129)) (Row.extend 3 (Row.single c130) (Row.extend 4 (Row.single c131) (Row.single c132)))) (Row.extend 8 (Row.extend 6 (Row.single c133) (Row.extend 7 (Row.single c134) (Row.single c135))) (Row.extend 9 (Row.single c136) (Row.extend 10 (Row.single c137) (Row.single c138))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c139) (Row.single c140)) (Row.extend 14 (Row.single c141) (Row.extend 15 (Row.single c142) (Row.single c143)))) (Row.extend 20 (Row.extend 17 (Row.single c144) (Row.extend 18 (Row.single c145) (Row.single c146))) (Row.extend 22 (Row.single c147) (Row.extend 24 (Row.single c148) (Row.single c149)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c150) (Row.single c151)) (Row.extend 40 (Row.single c152) (Row.extend 44 (Row.single c153) (Row.single c154)))) (Row.extend 60 (Row.extend 52 (Row.single c155) (Row.extend 56 (Row.single c156) (Row.single c157))) (Row.extend 64 (Row.single c158) (Row.extend 66 (Row.single c159) (Row.single c160))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c161) (Row.single c162)) (Row.extend 72 (Row.single c163) (Row.extend 73 (Row.single c164) (Row.single c165)))) (Row.extend 77 (Row.extend 75 (Row.single c166) (Row.extend 76 (Row.single c167) (Row.single c168))) (Row.extend 78 (Row.single c169) (Row.extend 79 (Row.single c170) (Row.single c171))))))),
   (Row.extend 90 (Row.single c172) (Row.single c173))⟩
def b256 : Book := ⟨Grid.plan256,x88021_64486,4817,2091702233,1,900,970,0,50,785,613454255594694595940557515229416,443663901883923216,520661379556531039578363120⟩
theorem c256 : b256.Checked := ⟨valid88021_64486,Grid.audit256,drift0,tail88021,by decide +kernel⟩
def b257 : Book := ⟨Grid.plan257,x88021_64486,4817,2091702233,1,900,970,0,50,785,582257112163039076031075315938832,443663901883923216,472223479256356816938140976⟩
theorem c257 : b257.Checked := ⟨valid88021_64486,Grid.audit257,drift1,tail88021,by decide +kernel⟩
def b258 : Book := ⟨Grid.plan258,x88021_64486,4817,2091702233,1,900,970,0,50,785,551059968731383556121593116648248,443663901883923216,435653104550358998229331704⟩
theorem c258 : b258.Checked := ⟨valid88021_64486,Grid.audit258,drift2,tail88021,by decide +kernel⟩
def b259 : Book := ⟨Grid.plan259,x88021_64486,4817,2091702233,1,900,970,0,50,785,541173615350185891281533717837664,443663901883923216,427624059721880704134760224⟩
theorem c259 : b259.Checked := ⟨valid88021_64486,Grid.audit259,drift3,tail88021,by decide +kernel⟩
def b260 : Book := ⟨Grid.plan260,x88021_64486,4817,2091702233,1,900,970,0,50,785,531287261968988226441474319027080,443663901883923216,410755892736034828972236744⟩
theorem c260 : b260.Checked := ⟨valid88021_64486,Grid.audit260,drift4,tail88021,by decide +kernel⟩
def b261 : Book := ⟨Grid.plan261,x88021_64486,4817,2091702233,1,900,970,0,50,785,521400908587790561601414920216496,443663901883923216,394262968041849862506072912⟩
theorem c261 : b261.Checked := ⟨valid88021_64486,Grid.audit261,drift5,tail88021,by decide +kernel⟩
def b262 : Book := ⟨Grid.plan262,x88021_64486,4817,2091702233,1,900,970,0,50,785,511514555206592896761355521405912,443663901883923216,386941144654620313446049152⟩
theorem c262 : b262.Checked := ⟨valid88021_64486,Grid.audit262,drift6,tail88021,by decide +kernel⟩
def b263 : Book := ⟨Grid.plan263,x88021_64486,4817,2091702233,1,900,970,0,50,785,504292050581702463804973972655328,443663901883923216,400462463216991427113100896⟩
theorem c263 : b263.Checked := ⟨valid88021_64486,Grid.audit263,drift7,tail88021,by decide +kernel⟩
def b264 : Book := ⟨Grid.plan264,x88021_64486,4817,2091702233,1,900,970,0,50,785,497069545956812030848592423904744,443663901883923216,414239622695592357510954120⟩
theorem c264 : b264.Checked := ⟨valid88021_64486,Grid.audit264,drift8,tail88021,by decide +kernel⟩
def b265 : Book := ⟨Grid.plan265,x88021_64486,4817,2091702233,1,900,970,0,50,785,489847041331921597892210875154160,443663901883923216,428302115013098975744120640⟩
theorem c265 : b265.Checked := ⟨valid88021_64486,Grid.audit265,drift9,tail88021,by decide +kernel⟩
def b266 : Book := ⟨Grid.plan266,x88021_64486,4817,2091702233,1,900,970,0,50,785,482624536707031164935829326403576,443663901883923216,442636432554079687956106800⟩
theorem c266 : b266.Checked := ⟨valid88021_64486,Grid.audit266,drift10,tail88021,by decide +kernel⟩
def b267 : Book := ⟨Grid.plan267,x88021_64486,4817,2091702233,1,900,970,0,50,785,446099695762761181258991426992992,443663901883923216,395458237168603280488490112⟩
theorem c267 : b267.Checked := ⟨valid88021_64486,Grid.audit267,drift11,tail88021,by decide +kernel⟩
def b268 : Book := ⟨Grid.plan268,x88021_64486,4817,2091702233,1,900,970,0,50,785,409574854818491197582153527582408,443663901883923216,351969504608447451422753616⟩
theorem c268 : b268.Checked := ⟨valid88021_64486,Grid.audit268,drift12,tail88021,by decide +kernel⟩
def b269 : Book := ⟨Grid.plan269,x88021_64486,4817,2091702233,1,900,970,0,50,785,373050013874221213905315628171824,443663901883923216,304741962167871958916976000⟩
theorem c269 : b269.Checked := ⟨valid88021_64486,Grid.audit269,drift13,tail88021,by decide +kernel⟩
def b270 : Book := ⟨Grid.plan270,x88021_64486,4817,2091702233,1,900,970,0,50,785,336525172929951230228477728761240,443663901883923216,269126529156164952182317104⟩
theorem c270 : b270.Checked := ⟨valid88021_64486,Grid.audit270,drift14,tail88021,by decide +kernel⟩
def b271 : Book := ⟨Grid.plan271,x88021_64486,4817,2091702233,1,900,970,0,50,785,321311122036139101621062629830656,443663901883923216,283728628655310156562866176⟩
theorem c271 : b271.Checked := ⟨valid88021_64486,Grid.audit271,drift15,tail88021,by decide +kernel⟩
def b272 : Book := ⟨Grid.plan272,x88021_64486,4817,2091702233,1,900,970,0,50,785,306097071142326973013647530900072,443663901883923216,275919115611505531819959680⟩
theorem c272 : b272.Checked := ⟨valid88021_64486,Grid.audit272,drift16,tail88021,by decide +kernel⟩
def b273 : Book := ⟨Grid.plan273,x88021_64486,4817,2091702233,1,900,970,0,50,785,290883020248514844406232431969488,443663901883923216,268586168287763654467270400⟩
theorem c273 : b273.Checked := ⟨valid88021_64486,Grid.audit273,drift17,tail88021,by decide +kernel⟩
def b274 : Book := ⟨Grid.plan274,x88021_64486,4817,2091702233,1,900,970,0,50,785,275668969354702715798817333038904,443663901883923216,252947820130506598876045632⟩
theorem c274 : b274.Checked := ⟨valid88021_64486,Grid.audit274,drift18,tail88021,by decide +kernel⟩
def b275 : Book := ⟨Grid.plan275,x88021_64486,4817,2091702233,1,900,970,0,50,785,245260563246982428538888492067676,443663901883923216,256557957920868370441658368⟩
theorem c275 : b275.Checked := ⟨valid88021_64486,Grid.audit275,drift19,tail88021,by decide +kernel⟩
def b276 : Book := ⟨Grid.plan276,x88021_64486,4817,2091702233,1,900,970,0,50,785,236292071077972877020261190045508,443663901883923216,262703890884273571707700224⟩
theorem c276 : b276.Checked := ⟨valid88021_64486,Grid.audit276,drift20,tail88021,by decide +kernel⟩
def b277 : Book := ⟨Grid.plan277,x88021_64486,4817,2091702233,1,900,970,0,50,785,227579377225818485423576167392000,443663901883923216,267336018650686789834291200⟩
theorem c277 : b277.Checked := ⟨valid88021_64486,Grid.audit277,drift21,tail88021,by decide +kernel⟩
def b278 : Book := ⟨Grid.plan278,x88021_64486,4817,2091702233,1,900,970,0,50,785,211210325742339516753291749928732,443663901883923216,302607776108757960879175680⟩
theorem c278 : b278.Checked := ⟨valid88021_64486,Grid.audit278,drift22,tail88021,by decide +kernel⟩
def b279 : Book := ⟨Grid.plan279,x88021_64486,4817,2091702233,1,900,970,0,50,785,198866109484215930841585287992856,443663901883923216,315249834014814077081691680⟩
theorem c279 : b279.Checked := ⟨valid88021_64486,Grid.audit279,drift23,tail88021,by decide +kernel⟩
def b280 : Book := ⟨Grid.plan280,x88021_64486,4817,2091702233,1,900,970,0,50,785,188675604396528169552798386749172,443663901883923216,334032220808430248027267808⟩
theorem c280 : b280.Checked := ⟨valid88021_64486,Grid.audit280,drift24,tail88021,by decide +kernel⟩
def b281 : Book := ⟨Grid.plan281,x88021_64486,4817,2091702233,1,900,970,0,50,785,179666460460512015943536054029952,443663901883923216,351575002393287255398903136⟩
theorem c281 : b281.Checked := ⟨valid88021_64486,Grid.audit281,drift25,tail88021,by decide +kernel⟩
def b282 : Book := ⟨Grid.plan282,x88021_64486,4817,2091702233,1,900,970,0,50,785,187635310810500196895103798397560,443663901883923216,371478038556522039102630656⟩
theorem c282 : b282.Checked := ⟨valid88021_64486,Grid.audit282,drift26,tail88021,by decide +kernel⟩
def b283 : Book := ⟨Grid.plan283,x88021_64486,4817,2091702233,1,900,970,0,50,785,201054957427739479960791220565412,443663901883923216,395508733183225639398111488⟩
theorem c283 : b283.Checked := ⟨valid88021_64486,Grid.audit283,drift27,tail88021,by decide +kernel⟩
def b284 : Book := ⟨Grid.plan284,x88021_64486,4817,2091702233,1,900,970,0,50,785,199085320901662295971008269645676,443663901883923216,391332596484564170134973568⟩
theorem c284 : b284.Checked := ⟨valid88021_64486,Grid.audit284,drift28,tail88021,by decide +kernel⟩
def b285 : Book := ⟨Grid.plan285,x88021_64486,4817,2091702233,1,900,970,0,50,785,192603186579847629940082463381072,443663901883923216,426824783097680944751267136⟩
theorem c285 : b285.Checked := ⟨valid88021_64486,Grid.audit285,drift29,tail88021,by decide +kernel⟩
def b286 : Book := ⟨Grid.plan286,x88021_64486,4817,2091702233,1,900,970,0,50,785,188984478298641131411644653018660,443663901883923216,465157697900021232597890112⟩
theorem c286 : b286.Checked := ⟨valid88021_64486,Grid.audit286,drift30,tail88021,by decide +kernel⟩
def b287 : Book := ⟨Grid.plan287,x88021_64486,4817,2091702233,1,900,970,0,50,785,192370959706772876545436677013040,443663901883923216,468036955194335472922694592⟩
theorem c287 : b287.Checked := ⟨valid88021_64486,Grid.audit287,drift31,tail88021,by decide +kernel⟩
def b288 : Book := ⟨Grid.plan288,x88021_64486,4817,2091702233,1,900,970,0,50,785,194110630145056664632102360565064,443663901883923216,475107963703941499432924752⟩
theorem c288 : b288.Checked := ⟨valid88021_64486,Grid.audit288,drift32,tail88021,by decide +kernel⟩
def b289 : Book := ⟨Grid.plan289,x88021_64486,4817,2091702233,1,900,970,0,50,785,195878226084760853214579878005644,443663901883923216,467594842742224926171060096⟩
theorem c289 : b289.Checked := ⟨valid88021_64486,Grid.audit289,drift33,tail88021,by decide +kernel⟩
def b290 : Book := ⟨Grid.plan290,x88021_64486,4817,2091702233,1,900,970,0,50,785,197671743202923577745088224308224,443663901883923216,491055100933399075409755440⟩
theorem c290 : b290.Checked := ⟨valid88021_64486,Grid.audit290,drift34,tail88021,by decide +kernel⟩
def b291 : Book := ⟨Grid.plan291,x88021_64486,4817,2091702233,1,900,970,0,50,785,198577646227662332575351001846400,443663901883923216,475534455551119650215228928⟩
theorem c291 : b291.Checked := ⟨valid88021_64486,Grid.audit291,drift35,tail88021,by decide +kernel⟩
def b292 : Book := ⟨Grid.plan292,x88021_64486,4817,2091702233,1,900,970,0,50,785,198663909076314649012291734523752,443663901883923216,481561006070110076581433616⟩
theorem c292 : b292.Checked := ⟨valid88021_64486,Grid.audit292,drift36,tail88021,by decide +kernel⟩
def b293 : Book := ⟨Grid.plan293,x88021_64486,4817,2091702233,1,900,970,0,50,785,198762740743977786809559594847560,443663901883923216,487457157013744954663687824⟩
theorem c293 : b293.Checked := ⟨valid88021_64486,Grid.audit293,drift37,tail88021,by decide +kernel⟩
def b294 : Book := ⟨Grid.plan294,x88021_64486,4817,2091702233,1,900,970,0,50,785,198872209699447848961658905861812,443663901883923216,485333522640586161966328560⟩
theorem c294 : b294.Checked := ⟨valid88021_64486,Grid.audit294,drift38,tail88021,by decide +kernel⟩
def b295 : Book := ⟨Grid.plan295,x88021_64486,4817,2091702233,1,900,970,0,50,785,198992734391309937876838092587844,443663901883923216,491179585205770334059531824⟩
theorem c295 : b295.Checked := ⟨valid88021_64486,Grid.audit295,drift39,tail88021,by decide +kernel⟩
def b296 : Book := ⟨Grid.plan296,x88021_64486,4817,2091702233,1,900,970,0,50,785,199124735224572517723788505388016,443663901883923216,481401043531264836219099104⟩
theorem c296 : b296.Checked := ⟨valid88021_64486,Grid.audit296,drift40,tail88021,by decide +kernel⟩
def b297 : Book := ⟨Grid.plan297,x88021_64486,4817,2091702233,1,900,970,0,50,785,199266344235763938495704337848088,443663901883923216,486988193206841957933798272⟩
theorem c297 : b297.Checked := ⟨valid88021_64486,Grid.audit297,drift41,tail88021,by decide +kernel⟩
def b298 : Book := ⟨Grid.plan298,x88021_64486,4817,2091702233,1,900,970,0,50,785,199418011626488048360287602916536,443663901883923216,484604804642734736877076944⟩
theorem c298 : b298.Checked := ⟨valid88021_64486,Grid.audit298,drift42,tail88021,by decide +kernel⟩
def b299 : Book := ⟨Grid.plan299,x88021_64486,4817,2091702233,1,900,970,0,50,785,199579430689749892497899527910448,443663901883923216,490097690017901411828745664⟩
theorem c299 : b299.Checked := ⟨valid88021_64486,Grid.audit299,drift43,tail88021,by decide +kernel⟩
def b300 : Book := ⟨Grid.plan300,x88021_64486,4817,2091702233,1,900,970,0,50,1050,199751060423745073443792438490680,443663901883923216,440261189840645966790868864⟩
theorem c300 : b300.Checked := ⟨valid88021_64486,Grid.audit300,drift44,tail88021,by decide +kernel⟩
def b301 : Book := ⟨Grid.plan301,x88021_64486,4817,2091702233,1,900,970,0,50,1050,203266581256614409825431929722620,443663901883923216,483214148290981777188166144⟩
theorem c301 : b301.Checked := ⟨valid88021_64486,Grid.audit301,drift45,tail88021,by decide +kernel⟩
theorem col0_2 : Column 970 999 0 50 785 1 900 :=
  ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c256) (Row.single c257)) (Row.extend 3 (Row.single c258) (Row.extend 4 (Row.single c259) (Row.single c260)))) (Row.extend 8 (Row.extend 6 (Row.single c261) (Row.extend 7 (Row.single c262) (Row.single c263))) (Row.extend 9 (Row.single c264) (Row.extend 10 (Row.single c265) (Row.single c266))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c267) (Row.single c268)) (Row.extend 14 (Row.single c269) (Row.extend 15 (Row.single c270) (Row.single c271)))) (Row.extend 20 (Row.extend 17 (Row.single c272) (Row.extend 18 (Row.single c273) (Row.single c274))) (Row.extend 22 (Row.single c275) (Row.extend 24 (Row.single c276) (Row.single c277)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c278) (Row.single c279)) (Row.extend 40 (Row.single c280) (Row.extend 44 (Row.single c281) (Row.single c282)))) (Row.extend 60 (Row.extend 52 (Row.single c283) (Row.extend 56 (Row.single c284) (Row.single c285))) (Row.extend 64 (Row.single c286) (Row.extend 66 (Row.single c287) (Row.single c288))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c289) (Row.single c290)) (Row.extend 72 (Row.single c291) (Row.extend 73 (Row.single c292) (Row.single c293)))) (Row.extend 77 (Row.extend 75 (Row.single c294) (Row.extend 76 (Row.single c295) (Row.single c296))) (Row.extend 78 (Row.single c297) (Row.extend 79 (Row.single c298) (Row.single c299))))))),
   (Row.extend 90 (Row.single c300) (Row.single c301))⟩
def b384 : Book := ⟨Grid.plan384,x88021_64487,4786,2091702233,1,900,1000,0,0,785,613454255594694595940557515229416,443663901883923216,504433900422446423590071896⟩
theorem c384 : b384.Checked := ⟨valid88021_64487,Grid.audit384,drift0,tail88021,by decide +kernel⟩
def b385 : Book := ⟨Grid.plan385,x88021_64487,4786,2091702233,1,900,1000,0,0,785,582257112163039076031075315938832,443663901883923216,456882369886014017016077184⟩
theorem c385 : b385.Checked := ⟨valid88021_64487,Grid.audit385,drift1,tail88021,by decide +kernel⟩
def b386 : Book := ⟨Grid.plan386,x88021_64487,4786,2091702233,1,900,1000,0,0,785,551059968731383556121593116648248,443663901883923216,420946108232638034492369808⟩
theorem c386 : b386.Checked := ⟨valid88021_64487,Grid.audit386,drift2,tail88021,by decide +kernel⟩
def b387 : Book := ⟨Grid.plan387,x88021_64487,4786,2091702233,1,900,1000,0,0,785,541173615350185891281533717837664,443663901883923216,412675149071137391598383200⟩
theorem c387 : b387.Checked := ⟨valid88021_64487,Grid.audit387,drift3,tail88021,by decide +kernel⟩
def b388 : Book := ⟨Grid.plan388,x88021_64487,4786,2091702233,1,900,1000,0,0,785,531287261968988226441474319027080,443663901883923216,395809060694455180088805216⟩
theorem c388 : b388.Checked := ⟨valid88021_64487,Grid.audit388,drift4,tail88021,by decide +kernel⟩
def b389 : Book := ⟨Grid.plan389,x88021_64487,4786,2091702233,1,900,1000,0,0,785,521400908587790561601414920216496,443663901883923216,379368745864597184939705808⟩
theorem c389 : b389.Checked := ⟨valid88021_64487,Grid.audit389,drift5,tail88021,by decide +kernel⟩
def b390 : Book := ⟨Grid.plan390,x88021_64487,4786,2091702233,1,900,1000,0,0,785,511514555206592896761355521405912,443663901883923216,371839829427609844650260808⟩
theorem c390 : b390.Checked := ⟨valid88021_64487,Grid.audit390,drift6,tail88021,by decide +kernel⟩
def b391 : Book := ⟨Grid.plan391,x88021_64487,4786,2091702233,1,900,1000,0,0,785,504292050581702463804973972655328,443663901883923216,384549657465666803678040576⟩
theorem c391 : b391.Checked := ⟨valid88021_64487,Grid.audit391,drift7,tail88021,by decide +kernel⟩
def b392 : Book := ⟨Grid.plan392,x88021_64487,4786,2091702233,1,900,1000,0,0,785,497069545956812030848592423904744,443663901883923216,397468607876898257674721552⟩
theorem c392 : b392.Checked := ⟨valid88021_64487,Grid.audit392,drift8,tail88021,by decide +kernel⟩
def b393 : Book := ⟨Grid.plan393,x88021_64487,4786,2091702233,1,900,1000,0,0,785,489847041331921597892210875154160,443663901883923216,410671386344325541067230224⟩
theorem c393 : b393.Checked := ⟨valid88021_64487,Grid.audit393,drift9,tail88021,by decide +kernel⟩
def b394 : Book := ⟨Grid.plan394,x88021_64487,4786,2091702233,1,900,1000,0,0,785,482624536707031164935829326403576,443663901883923216,424075824900910125548954416⟩
theorem c394 : b394.Checked := ⟨valid88021_64487,Grid.audit394,drift10,tail88021,by decide +kernel⟩
def b395 : Book := ⟨Grid.plan395,x88021_64487,4786,2091702233,1,900,1000,0,0,785,446099695762761181258991426992992,443663901883923216,378147726011953979933917440⟩
theorem c395 : b395.Checked := ⟨valid88021_64487,Grid.audit395,drift11,tail88021,by decide +kernel⟩
def b396 : Book := ⟨Grid.plan396,x88021_64487,4786,2091702233,1,900,1000,0,0,785,409574854818491197582153527582408,443663901883923216,335849766379794576065931256⟩
theorem c396 : b396.Checked := ⟨valid88021_64487,Grid.audit396,drift12,tail88021,by decide +kernel⟩
def b397 : Book := ⟨Grid.plan397,x88021_64487,4786,2091702233,1,900,1000,0,0,785,373050013874221213905315628171824,443663901883923216,304062126139192901616230256⟩
theorem c397 : b397.Checked := ⟨valid88021_64487,Grid.audit397,drift13,tail88021,by decide +kernel⟩
def b398 : Book := ⟨Grid.plan398,x88021_64487,4786,2091702233,1,900,1000,0,0,785,336525172929951230228477728761240,443663901883923216,268488562452765749549730504⟩
theorem c398 : b398.Checked := ⟨valid88021_64487,Grid.audit398,drift14,tail88021,by decide +kernel⟩
def b399 : Book := ⟨Grid.plan399,x88021_64487,4786,2091702233,1,900,1000,0,0,785,321311122036139101621062629830656,443663901883923216,260397526133529521164358400⟩
theorem c399 : b399.Checked := ⟨valid88021_64487,Grid.audit399,drift15,tail88021,by decide +kernel⟩
def b400 : Book := ⟨Grid.plan400,x88021_64487,4786,2091702233,1,900,1000,0,0,785,306097071142326973013647530900072,443663901883923216,252701129208545455478203200⟩
theorem c400 : b400.Checked := ⟨valid88021_64487,Grid.audit400,drift16,tail88021,by decide +kernel⟩
def b401 : Book := ⟨Grid.plan401,x88021_64487,4786,2091702233,1,900,1000,0,0,785,290883020248514844406232431969488,443663901883923216,245399257369446515157770352⟩
theorem c401 : b401.Checked := ⟨valid88021_64487,Grid.audit401,drift17,tail88021,by decide +kernel⟩
def b402 : Book := ⟨Grid.plan402,x88021_64487,4786,2091702233,1,900,1000,0,0,785,275668969354702715798817333038904,443663901883923216,252189461740522956263847360⟩
theorem c402 : b402.Checked := ⟨valid88021_64487,Grid.audit402,drift18,tail88021,by decide +kernel⟩
def b403 : Book := ⟨Grid.plan403,x88021_64487,4786,2091702233,1,900,1000,0,0,785,245260563246982428538888492067676,443663901883923216,234217207345537359110828880⟩
theorem c403 : b403.Checked := ⟨valid88021_64487,Grid.audit403,drift19,tail88021,by decide +kernel⟩
def b404 : Book := ⟨Grid.plan404,x88021_64487,4786,2091702233,1,900,1000,0,0,785,236292071077972877020261190045508,443663901883923216,261708485293006067321024000⟩
theorem c404 : b404.Checked := ⟨valid88021_64487,Grid.audit404,drift20,tail88021,by decide +kernel⟩
def b405 : Book := ⟨Grid.plan405,x88021_64487,4786,2091702233,1,900,1000,0,0,785,227579377225818485423576167392000,443663901883923216,266274498335768238014054400⟩
theorem c405 : b405.Checked := ⟨valid88021_64487,Grid.audit405,drift21,tail88021,by decide +kernel⟩
def b406 : Book := ⟨Grid.plan406,x88021_64487,4786,2091702233,1,900,1000,0,0,785,211210325742339516753291749928732,443663901883923216,277177828687596816110004480⟩
theorem c406 : b406.Checked := ⟨valid88021_64487,Grid.audit406,drift22,tail88021,by decide +kernel⟩
def b407 : Book := ⟨Grid.plan407,x88021_64487,4786,2091702233,1,900,1000,0,0,785,198866109484215930841585287992856,443663901883923216,313611823094484828763420192⟩
theorem c407 : b407.Checked := ⟨valid88021_64487,Grid.audit407,drift23,tail88021,by decide +kernel⟩
def b408 : Book := ⟨Grid.plan408,x88021_64487,4786,2091702233,1,900,1000,0,0,785,188675604396528169552798386749172,443663901883923216,332169594473945584621795840⟩
theorem c408 : b408.Checked := ⟨valid88021_64487,Grid.audit408,drift24,tail88021,by decide +kernel⟩
def b409 : Book := ⟨Grid.plan409,x88021_64487,4786,2091702233,1,900,1000,0,0,785,179666460460512015943536054029952,443663901883923216,349465641272048816995689664⟩
theorem c409 : b409.Checked := ⟨valid88021_64487,Grid.audit409,drift25,tail88021,by decide +kernel⟩
def b410 : Book := ⟨Grid.plan410,x88021_64487,4786,2091702233,1,900,1000,0,0,785,187635310810500196895103798397560,443663901883923216,369037216015636122986935232⟩
theorem c410 : b410.Checked := ⟨valid88021_64487,Grid.audit410,drift26,tail88021,by decide +kernel⟩
def b411 : Book := ⟨Grid.plan411,x88021_64487,4786,2091702233,1,900,1000,0,0,785,201054957427739479960791220565412,443663901883923216,392755256396991018058431232⟩
theorem c411 : b411.Checked := ⟨valid88021_64487,Grid.audit411,drift27,tail88021,by decide +kernel⟩
def b412 : Book := ⟨Grid.plan412,x88021_64487,4786,2091702233,1,900,1000,0,0,785,199085320901662295971008269645676,443663901883923216,388604174583187326816970176⟩
theorem c412 : b412.Checked := ⟨valid88021_64487,Grid.audit412,drift28,tail88021,by decide +kernel⟩
def b413 : Book := ⟨Grid.plan413,x88021_64487,4786,2091702233,1,900,1000,0,0,785,192603186579847629940082463381072,443663901883923216,423638848537424936617065984⟩
theorem c413 : b413.Checked := ⟨valid88021_64487,Grid.audit413,drift29,tail88021,by decide +kernel⟩
def b414 : Book := ⟨Grid.plan414,x88021_64487,4786,2091702233,1,900,1000,0,0,785,188984478298641131411644653018660,443663901883923216,461479316925317625124196496⟩
theorem c414 : b414.Checked := ⟨valid88021_64487,Grid.audit414,drift30,tail88021,by decide +kernel⟩
def b415 : Book := ⟨Grid.plan415,x88021_64487,4786,2091702233,1,900,1000,0,0,785,192370959706772876545436677013040,443663901883923216,464255535228515303523984384⟩
theorem c415 : b415.Checked := ⟨valid88021_64487,Grid.audit415,drift31,tail88021,by decide +kernel⟩
def b416 : Book := ⟨Grid.plan416,x88021_64487,4786,2091702233,1,900,1000,0,0,785,194110630145056664632102360565064,443663901883923216,471178120510835931061645056⟩
theorem c416 : b416.Checked := ⟨valid88021_64487,Grid.audit416,drift32,tail88021,by decide +kernel⟩
def b417 : Book := ⟨Grid.plan417,x88021_64487,4786,2091702233,1,900,1000,0,0,785,195878226084760853214579878005644,443663901883923216,485902941879170642769242832⟩
theorem c417 : b417.Checked := ⟨valid88021_64487,Grid.audit417,drift33,tail88021,by decide +kernel⟩
def b418 : Book := ⟨Grid.plan418,x88021_64487,4786,2091702233,1,900,1000,0,0,785,197671743202923577745088224308224,443663901883923216,486867882349068545427224640⟩
theorem c418 : b418.Checked := ⟨valid88021_64487,Grid.audit418,drift34,tail88021,by decide +kernel⟩
def b419 : Book := ⟨Grid.plan419,x88021_64487,4786,2091702233,1,900,1000,0,0,785,198577646227662332575351001846400,443663901883923216,494045032695036380463161088⟩
theorem c419 : b419.Checked := ⟨valid88021_64487,Grid.audit419,drift35,tail88021,by decide +kernel⟩
def b420 : Book := ⟨Grid.plan420,x88021_64487,4786,2091702233,1,900,1000,0,0,785,198663909076314649012291734523752,443663901883923216,477480502440201037788755784⟩
theorem c420 : b420.Checked := ⟨valid88021_64487,Grid.audit420,drift36,tail88021,by decide +kernel⟩
def b421 : Book := ⟨Grid.plan421,x88021_64487,4786,2091702233,1,900,1000,0,0,785,198762740743977786809559594847560,443663901883923216,483289126469525674803166008⟩
theorem c421 : b421.Checked := ⟨valid88021_64487,Grid.audit421,drift37,tail88021,by decide +kernel⟩
def b422 : Book := ⟨Grid.plan422,x88021_64487,4786,2091702233,1,900,1000,0,0,785,198872209699447848961658905861812,443663901883923216,481144526567516981177090016⟩
theorem c422 : b422.Checked := ⟨valid88021_64487,Grid.audit422,drift38,tail88021,by decide +kernel⟩
def b423 : Book := ⟨Grid.plan423,x88021_64487,4786,2091702233,1,900,1000,0,0,785,198992734391309937876838092587844,443663901883923216,486871060905839376463975368⟩
theorem c423 : b423.Checked := ⟨valid88021_64487,Grid.audit423,drift39,tail88021,by decide +kernel⟩
def b424 : Book := ⟨Grid.plan424,x88021_64487,4786,2091702233,1,900,1000,0,0,785,199124735224572517723788505388016,443663901883923216,492600648537780538093881480⟩
theorem c424 : b424.Checked := ⟨valid88021_64487,Grid.audit424,drift40,tail88021,by decide +kernel⟩
def b425 : Book := ⟨Grid.plan425,x88021_64487,4786,2091702233,1,900,1000,0,0,785,199266344235763938495704337848088,443663901883923216,498291134184273411780566400⟩
theorem c425 : b425.Checked := ⟨valid88021_64487,Grid.audit425,drift41,tail88021,by decide +kernel⟩
def b426 : Book := ⟨Grid.plan426,x88021_64487,4786,2091702233,1,900,1000,0,0,785,199418011626488048360287602916536,443663901883923216,480315442544949568256629216⟩
theorem c426 : b426.Checked := ⟨valid88021_64487,Grid.audit426,drift42,tail88021,by decide +kernel⟩
def b427 : Book := ⟨Grid.plan427,x88021_64487,4786,2091702233,1,900,1000,0,0,785,199579430689749892497899527910448,443663901883923216,485710717069730802155304512⟩
theorem c427 : b427.Checked := ⟨valid88021_64487,Grid.audit427,drift43,tail88021,by decide +kernel⟩
def b428 : Book := ⟨Grid.plan428,x88021_64487,4786,2091702233,1,900,1000,0,0,1050,199751060423745073443792438490680,443663901883923216,491782926617077931144066520⟩
theorem c428 : b428.Checked := ⟨valid88021_64487,Grid.audit428,drift44,tail88021,by decide +kernel⟩
def b429 : Book := ⟨Grid.plan429,x88021_64487,4786,2091702233,1,900,1000,0,0,1050,203266581256614409825431929722620,443663901883923216,478703073713308261154706432⟩
theorem c429 : b429.Checked := ⟨valid88021_64487,Grid.audit429,drift45,tail88021,by decide +kernel⟩
theorem col0_3 : Column 1000 1467 0 0 785 1 900 :=
  ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c384) (Row.single c385)) (Row.extend 3 (Row.single c386) (Row.extend 4 (Row.single c387) (Row.single c388)))) (Row.extend 8 (Row.extend 6 (Row.single c389) (Row.extend 7 (Row.single c390) (Row.single c391))) (Row.extend 9 (Row.single c392) (Row.extend 10 (Row.single c393) (Row.single c394))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c395) (Row.single c396)) (Row.extend 14 (Row.single c397) (Row.extend 15 (Row.single c398) (Row.single c399)))) (Row.extend 20 (Row.extend 17 (Row.single c400) (Row.extend 18 (Row.single c401) (Row.single c402))) (Row.extend 22 (Row.single c403) (Row.extend 24 (Row.single c404) (Row.single c405)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c406) (Row.single c407)) (Row.extend 40 (Row.single c408) (Row.extend 44 (Row.single c409) (Row.single c410)))) (Row.extend 60 (Row.extend 52 (Row.single c411) (Row.extend 56 (Row.single c412) (Row.single c413))) (Row.extend 64 (Row.single c414) (Row.extend 66 (Row.single c415) (Row.single c416))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c417) (Row.single c418)) (Row.extend 72 (Row.single c419) (Row.extend 73 (Row.single c420) (Row.single c421)))) (Row.extend 77 (Row.extend 75 (Row.single c422) (Row.extend 76 (Row.single c423) (Row.single c424))) (Row.extend 78 (Row.single c425) (Row.extend 79 (Row.single c426) (Row.single c427))))))),
   (Row.extend 90 (Row.single c428) (Row.single c429))⟩
def b512 : Book := ⟨Grid.plan512,x88021_64504,4309,2091702233,1,900,1468,0,0,785,613454255594694595940557515229416,443663901883923216,708885797558111014965285344⟩
theorem c512 : b512.Checked := ⟨valid88021_64504,Grid.audit512,drift0,tail88021,by decide +kernel⟩
def b513 : Book := ⟨Grid.plan513,x88021_64504,4309,2091702233,1,900,1468,0,0,785,582257112163039076031075315938832,443663901883923216,651559346108753937928732736⟩
theorem c513 : b513.Checked := ⟨valid88021_64504,Grid.audit513,drift1,tail88021,by decide +kernel⟩
def b514 : Book := ⟨Grid.plan514,x88021_64504,4309,2091702233,1,900,1468,0,0,785,551059968731383556121593116648248,443663901883923216,608712226035922965317113760⟩
theorem c514 : b514.Checked := ⟨valid88021_64504,Grid.audit514,drift2,tail88021,by decide +kernel⟩
def b515 : Book := ⟨Grid.plan515,x88021_64504,4309,2091702233,1,900,1468,0,0,785,541173615350185891281533717837664,443663901883923216,604221890444647996878289856⟩
theorem c515 : b515.Checked := ⟨valid88021_64504,Grid.audit515,drift3,tail88021,by decide +kernel⟩
def b516 : Book := ⟨Grid.plan516,x88021_64504,4309,2091702233,1,900,1468,0,0,785,531287261968988226441474319027080,443663901883923216,587987980393512618750016592⟩
theorem c516 : b516.Checked := ⟨valid88021_64504,Grid.audit516,drift4,tail88021,by decide +kernel⟩
def b517 : Book := ⟨Grid.plan517,x88021_64504,4309,2091702233,1,900,1468,0,0,785,521400908587790561601414920216496,443663901883923216,571954354413784687490519136⟩
theorem c517 : b517.Checked := ⟨valid88021_64504,Grid.audit517,drift5,tail88021,by decide +kernel⟩
def b518 : Book := ⟨Grid.plan518,x88021_64504,4309,2091702233,1,900,1468,0,0,785,511514555206592896761355521405912,443663901883923216,567632717973131053015440864⟩
theorem c518 : b518.Checked := ⟨valid88021_64504,Grid.audit518,drift6,tail88021,by decide +kernel⟩
def b519 : Book := ⟨Grid.plan519,x88021_64504,4309,2091702233,1,900,1468,0,0,785,504292050581702463804973972655328,443663901883923216,591154495068563885491996096⟩
theorem c519 : b519.Checked := ⟨valid88021_64504,Grid.audit519,drift7,tail88021,by decide +kernel⟩
def b520 : Book := ⟨Grid.plan520,x88021_64504,4309,2091702233,1,900,1468,0,0,785,497069545956812030848592423904744,443663901883923216,615261554601961372589574944⟩
theorem c520 : b520.Checked := ⟨valid88021_64504,Grid.audit520,drift8,tail88021,by decide +kernel⟩
def b521 : Book := ⟨Grid.plan521,x88021_64504,4309,2091702233,1,900,1468,0,0,785,489847041331921597892210875154160,443663901883923216,639855653053364789149710784⟩
theorem c521 : b521.Checked := ⟨valid88021_64504,Grid.audit521,drift9,tail88021,by decide +kernel⟩
def b522 : Book := ⟨Grid.plan522,x88021_64504,4309,2091702233,1,900,1468,0,0,785,482624536707031164935829326403576,443663901883923216,664852707587641851460960064⟩
theorem c522 : b522.Checked := ⟨valid88021_64504,Grid.audit522,drift10,tail88021,by decide +kernel⟩
def b523 : Book := ⟨Grid.plan523,x88021_64504,4309,2091702233,1,900,1468,0,0,785,446099695762761181258991426992992,443663901883923216,604096518364687690917996288⟩
theorem c523 : b523.Checked := ⟨valid88021_64504,Grid.audit523,drift11,tail88021,by decide +kernel⟩
def b524 : Book := ⟨Grid.plan524,x88021_64504,4309,2091702233,1,900,1468,0,0,785,409574854818491197582153527582408,443663901883923216,547561904847867048301212512⟩
theorem c524 : b524.Checked := ⟨valid88021_64504,Grid.audit524,drift12,tail88021,by decide +kernel⟩
def b525 : Book := ⟨Grid.plan525,x88021_64504,4309,2091702233,1,900,1468,0,0,785,373050013874221213905315628171824,443663901883923216,484554943934390971837753824⟩
theorem c525 : b525.Checked := ⟨valid88021_64504,Grid.audit525,drift13,tail88021,by decide +kernel⟩
def b526 : Book := ⟨Grid.plan526,x88021_64504,4309,2091702233,1,900,1468,0,0,785,336525172929951230228477728761240,443663901883923216,436679742439649175742935520⟩
theorem c526 : b526.Checked := ⟨valid88021_64504,Grid.audit526,drift14,tail88021,by decide +kernel⟩
def b527 : Book := ⟨Grid.plan527,x88021_64504,4309,2091702233,1,900,1468,0,0,785,321311122036139101621062629830656,443663901883923216,428508430315113535157464064⟩
theorem c527 : b527.Checked := ⟨valid88021_64504,Grid.audit527,drift15,tail88021,by decide +kernel⟩
def b528 : Book := ⟨Grid.plan528,x88021_64504,4309,2091702233,1,900,1468,0,0,785,306097071142326973013647530900072,443663901883923216,420678769554731790666848144⟩
theorem c528 : b528.Checked := ⟨valid88021_64504,Grid.audit528,drift16,tail88021,by decide +kernel⟩
def b529 : Book := ⟨Grid.plan529,x88021_64504,4309,2091702233,1,900,1468,0,0,785,290883020248514844406232431969488,443663901883923216,413293749195416133150810368⟩
theorem c529 : b529.Checked := ⟨valid88021_64504,Grid.audit529,drift17,tail88021,by decide +kernel⟩
def b530 : Book := ⟨Grid.plan530,x88021_64504,4309,2091702233,1,900,1468,0,0,785,275668969354702715798817333038904,443663901883923216,430268817367111653450409792⟩
theorem c530 : b530.Checked := ⟨valid88021_64504,Grid.audit530,drift18,tail88021,by decide +kernel⟩
def b531 : Book := ⟨Grid.plan531,x88021_64504,4309,2091702233,1,900,1468,0,0,785,245260563246982428538888492067676,443663901883923216,394601527291719234600779552⟩
theorem c531 : b531.Checked := ⟨valid88021_64504,Grid.audit531,drift19,tail88021,by decide +kernel⟩
def b532 : Book := ⟨Grid.plan532,x88021_64504,4309,2091702233,1,900,1468,0,0,785,236292071077972877020261190045508,443663901883923216,400442712557102385481161984⟩
theorem c532 : b532.Checked := ⟨valid88021_64504,Grid.audit532,drift20,tail88021,by decide +kernel⟩
def b533 : Book := ⟨Grid.plan533,x88021_64504,4309,2091702233,1,900,1468,0,0,785,227579377225818485423576167392000,443663901883923216,441449800136905942586818560⟩
theorem c533 : b533.Checked := ⟨valid88021_64504,Grid.audit533,drift21,tail88021,by decide +kernel⟩
def b534 : Book := ⟨Grid.plan534,x88021_64504,4309,2091702233,1,900,1468,0,0,785,211210325742339516753291749928732,443663901883923216,452293161955424331020716544⟩
theorem c534 : b534.Checked := ⟨valid88021_64504,Grid.audit534,drift22,tail88021,by decide +kernel⟩
def b535 : Book := ⟨Grid.plan535,x88021_64504,4309,2091702233,1,900,1468,0,0,785,198866109484215930841585287992856,443663901883923216,466118325006282457080587360⟩
theorem c535 : b535.Checked := ⟨valid88021_64504,Grid.audit535,drift23,tail88021,by decide +kernel⟩
def b536 : Book := ⟨Grid.plan536,x88021_64504,4309,2091702233,1,900,1468,0,0,785,188675604396528169552798386749172,443663901883923216,488824913255590650536551392⟩
theorem c536 : b536.Checked := ⟨valid88021_64504,Grid.audit536,drift24,tail88021,by decide +kernel⟩
def b537 : Book := ⟨Grid.plan537,x88021_64504,4309,2091702233,1,900,1468,0,0,785,179666460460512015943536054029952,443663901883923216,509942597111093738830510944⟩
theorem c537 : b537.Checked := ⟨valid88021_64504,Grid.audit537,drift25,tail88021,by decide +kernel⟩
def b538 : Book := ⟨Grid.plan538,x88021_64504,4309,2091702233,1,900,1468,0,0,785,187635310810500196895103798397560,443663901883923216,539409930048592890854756400⟩
theorem c538 : b538.Checked := ⟨valid88021_64504,Grid.audit538,drift26,tail88021,by decide +kernel⟩
def b539 : Book := ⟨Grid.plan539,x88021_64504,4309,2091702233,1,900,1468,0,0,785,201054957427739479960791220565412,443663901883923216,576067162374495502707222304⟩
theorem c539 : b539.Checked := ⟨valid88021_64504,Grid.audit539,drift27,tail88021,by decide +kernel⟩
def b540 : Book := ⟨Grid.plan540,x88021_64504,4309,2091702233,1,900,1468,0,0,785,199085320901662295971008269645676,443663901883923216,613557764739556700616272000⟩
theorem c540 : b540.Checked := ⟨valid88021_64504,Grid.audit540,drift28,tail88021,by decide +kernel⟩
def b541 : Book := ⟨Grid.plan541,x88021_64504,4309,2091702233,1,900,1468,0,0,785,192603186579847629940082463381072,443663901883923216,661471300270046642955079168⟩
theorem c541 : b541.Checked := ⟨valid88021_64504,Grid.audit541,drift29,tail88021,by decide +kernel⟩
def b542 : Book := ⟨Grid.plan542,x88021_64504,4309,2091702233,1,900,1468,0,0,785,188984478298641131411644653018660,443663901883923216,713833815718118047624392480⟩
theorem c542 : b542.Checked := ⟨valid88021_64504,Grid.audit542,drift30,tail88021,by decide +kernel⟩
def b543 : Book := ⟨Grid.plan543,x88021_64504,4309,2091702233,1,900,1468,0,0,785,192370959706772876545436677013040,443663901883923216,717574830643211371398807936⟩
theorem c543 : b543.Checked := ⟨valid88021_64504,Grid.audit543,drift31,tail88021,by decide +kernel⟩
def b544 : Book := ⟨Grid.plan544,x88021_64504,4309,2091702233,1,900,1468,0,0,785,194110630145056664632102360565064,443663901883923216,728920702296842464139044544⟩
theorem c544 : b544.Checked := ⟨valid88021_64504,Grid.audit544,drift32,tail88021,by decide +kernel⟩
def b545 : Book := ⟨Grid.plan545,x88021_64504,4309,2091702233,1,900,1468,0,0,785,195878226084760853214579878005644,443663901883923216,750819152604462847880221776⟩
theorem c545 : b545.Checked := ⟨valid88021_64504,Grid.audit545,drift33,tail88021,by decide +kernel⟩
def b546 : Book := ⟨Grid.plan546,x88021_64504,4309,2091702233,1,900,1468,0,0,785,197671743202923577745088224308224,443663901883923216,752121079614075857618960480⟩
theorem c546 : b546.Checked := ⟨valid88021_64504,Grid.audit546,drift34,tail88021,by decide +kernel⟩
def b547 : Book := ⟨Grid.plan547,x88021_64504,4309,2091702233,1,900,1468,0,0,785,198577646227662332575351001846400,443663901883923216,763031962631101065629182080⟩
theorem c547 : b547.Checked := ⟨valid88021_64504,Grid.audit547,drift35,tail88021,by decide +kernel⟩
def b548 : Book := ⟨Grid.plan548,x88021_64504,4309,2091702233,1,900,1468,0,0,785,198663909076314649012291734523752,443663901883923216,772032196546707748823031616⟩
theorem c548 : b548.Checked := ⟨valid88021_64504,Grid.audit548,drift36,tail88021,by decide +kernel⟩
def b549 : Book := ⟨Grid.plan549,x88021_64504,4309,2091702233,1,900,1468,0,0,785,198762740743977786809559594847560,443663901883923216,781023534439168677179699248⟩
theorem c549 : b549.Checked := ⟨valid88021_64504,Grid.audit549,drift37,tail88021,by decide +kernel⟩
def b550 : Book := ⟨Grid.plan550,x88021_64504,4309,2091702233,1,900,1468,0,0,785,198872209699447848961658905861812,443663901883923216,778502281861322559565286480⟩
theorem c550 : b550.Checked := ⟨valid88021_64504,Grid.audit550,drift38,tail88021,by decide +kernel⟩
def b551 : Book := ⟨Grid.plan551,x88021_64504,4309,2091702233,1,900,1468,0,0,785,198992734391309937876838092587844,443663901883923216,787398732119939758066404976⟩
theorem c551 : b551.Checked := ⟨valid88021_64504,Grid.audit551,drift39,tail88021,by decide +kernel⟩
def b552 : Book := ⟨Grid.plan552,x88021_64504,4309,2091702233,1,900,1468,0,0,785,199124735224572517723788505388016,443663901883923216,796062443142645858308364384⟩
theorem c552 : b552.Checked := ⟨valid88021_64504,Grid.audit552,drift40,tail88021,by decide +kernel⟩
def b553 : Book := ⟨Grid.plan553,x88021_64504,4309,2091702233,1,900,1468,0,0,785,199266344235763938495704337848088,443663901883923216,804847044796580056892202080⟩
theorem c553 : b553.Checked := ⟨valid88021_64504,Grid.audit553,drift41,tail88021,by decide +kernel⟩
def b554 : Book := ⟨Grid.plan554,x88021_64504,4309,2091702233,1,900,1468,0,0,785,199418011626488048360287602916536,443663901883923216,802068143674328393713527904⟩
theorem c554 : b554.Checked := ⟨valid88021_64504,Grid.audit554,drift42,tail88021,by decide +kernel⟩
def b555 : Book := ⟨Grid.plan555,x88021_64504,4309,2091702233,1,900,1468,0,0,785,199579430689749892497899527910448,443663901883923216,810577192805026509248477408⟩
theorem c555 : b555.Checked := ⟨valid88021_64504,Grid.audit555,drift43,tail88021,by decide +kernel⟩
def b556 : Book := ⟨Grid.plan556,x88021_64504,4309,2091702233,1,900,1468,0,0,1050,199751060423745073443792438490680,443663901883923216,641151275305858410535165840⟩
theorem c556 : b556.Checked := ⟨valid88021_64504,Grid.audit556,drift44,tail88021,by decide +kernel⟩
def b557 : Book := ⟨Grid.plan557,x88021_64504,4309,2091702233,1,900,1468,0,0,1050,203266581256614409825431929722620,443663901883923216,700621767254464821119427840⟩
theorem c557 : b557.Checked := ⟨valid88021_64504,Grid.audit557,drift45,tail88021,by decide +kernel⟩
theorem col0_4 : Column 1468 5460 0 0 785 1 900 :=
  ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c512) (Row.single c513)) (Row.extend 3 (Row.single c514) (Row.extend 4 (Row.single c515) (Row.single c516)))) (Row.extend 8 (Row.extend 6 (Row.single c517) (Row.extend 7 (Row.single c518) (Row.single c519))) (Row.extend 9 (Row.single c520) (Row.extend 10 (Row.single c521) (Row.single c522))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c523) (Row.single c524)) (Row.extend 14 (Row.single c525) (Row.extend 15 (Row.single c526) (Row.single c527)))) (Row.extend 20 (Row.extend 17 (Row.single c528) (Row.extend 18 (Row.single c529) (Row.single c530))) (Row.extend 22 (Row.single c531) (Row.extend 24 (Row.single c532) (Row.single c533)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c534) (Row.single c535)) (Row.extend 40 (Row.single c536) (Row.extend 44 (Row.single c537) (Row.single c538)))) (Row.extend 60 (Row.extend 52 (Row.single c539) (Row.extend 56 (Row.single c540) (Row.single c541))) (Row.extend 64 (Row.single c542) (Row.extend 66 (Row.single c543) (Row.single c544))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c545) (Row.single c546)) (Row.extend 72 (Row.single c547) (Row.extend 73 (Row.single c548) (Row.single c549)))) (Row.extend 77 (Row.extend 75 (Row.single c550) (Row.extend 76 (Row.single c551) (Row.single c552))) (Row.extend 78 (Row.single c553) (Row.extend 79 (Row.single c554) (Row.single c555))))))),
   (Row.extend 90 (Row.single c556) (Row.single c557))⟩
end Iris71.Geo.Radial.Quintic.Catalog
end AgMerge_QuinticBooks0

section AgMerge_QuinticBooks1
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Quintic.Catalog
open Atlas71.Physical.Mixed.Numeric
theorem tail75000 : depthTail 75000 24618 = 233863991549338920 := by decide +kernel
theorem drift46 : drift 75000 24618 2019925433 494200 5 901 1 15001 = 265642368307605701249768818785984 := by decide +kernel
theorem drift47 : drift 75000 24618 2019925433 472899 5 901 2 15001 = 252135600577974685264338202521318 := by decide +kernel
theorem drift48 : drift 75000 24618 2019925433 451597 5 901 3 15001 = 238628291337976012888876848781002 := by decide +kernel
theorem drift49 : drift 75000 24618 2019925433 447336 5 901 4 15001 = 234348860273209883027212817592336 := by decide +kernel
theorem drift50 : drift 75000 24618 2019925433 443076 5 901 5 15001 = 230069970718811409555579523879320 := by decide +kernel
theorem drift51 : drift 75000 24618 2019925433 438816 5 901 6 15001 = 225791081164412936083946230166304 := by decide +kernel
theorem drift52 : drift 75000 24618 2019925433 434555 5 901 7 15001 = 221511650099646806222282198977638 := by decide +kernel
theorem drift53 : drift 75000 24618 2019925433 432425 5 901 8 15001 = 218386177628356443516119728399122 := by decide +kernel
theorem drift54 : drift 75000 24618 2019925433 430295 5 901 9 15001 = 215260705157066080809957257820606 := by decide +kernel
theorem drift55 : drift 75000 24618 2019925433 428165 5 901 10 15001 = 212135232685775718103794787242090 := by decide +kernel
theorem drift56 : drift 75000 24618 2019925433 426035 5 901 11 15001 = 209009760214485355397632316663574 := by decide +kernel
theorem drift57 : drift 75000 24618 2019925433 400473 5 901 12 15001 = 193195616808270461491229316654258 := by decide +kernel
theorem drift58 : drift 75000 24618 2019925433 374911 5 901 13 15001 = 177381473402055567584826316644942 := by decide +kernel
theorem drift59 : drift 75000 24618 2019925433 349348 5 901 14 15001 = 161566788485473017288392579159976 := by decide +kernel
theorem drift60 : drift 75000 24618 2019925433 323786 5 901 15 15001 = 145752645079258123381989579150660 := by decide +kernel
theorem drift61 : drift 75000 24618 2019925433 306745 5 901 17 15001 = 132580656127661076986808961710978 := by decide +kernel
theorem drift62 : drift 75000 24618 2019925433 289704 5 901 19 15001 = 119408667176064030591628344271296 := by decide +kernel
theorem drift63 : drift 75000 24618 2019925433 272662 5 901 21 12984 = 106244628561792699364224830524596 := by decide +kernel
theorem drift64 : drift 75000 24618 2019925433 272662 5 901 25 10907 = 98595140444998643058061373635956 := by decide +kernel
theorem drift65 : drift 75000 24618 2019925433 272662 5 901 29 9403 = 91512037526551268237188379465892 := by decide +kernel
theorem drift66 : drift 75000 24618 2019925433 274792 5 901 33 8328 = 86170221647538851816630591793828 := by decide +kernel
theorem drift67 : drift 75000 24618 2019925433 280473 5 901 41 6841 = 77860549081838250703148041242432 := by decide +kernel
theorem drift68 : drift 75000 24618 2019925433 322189 5 901 49 6576 = 87131758711792584836079593091504 := by decide +kernel
theorem drift69 : drift 75000 24618 2019925433 334011 5 901 57 5860 = 83474365479157694960442072415566 := by decide +kernel
theorem drift70 : drift 75000 24618 2019925433 339763 5 901 61 5570 = 81908538805836013171607007183696 := by decide +kernel
theorem drift71 : drift 75000 24618 2019925433 352544 5 901 65 5424 = 83377466632168443228755278914984 := by decide +kernel
theorem drift72 : drift 75000 24618 2019925433 365325 5 901 69 5295 = 84898657398070543421801539096488 := by decide +kernel
theorem drift73 : drift 75000 24618 2019925433 377204 5 901 73 5168 = 86106922293526234266683443438728 := by decide +kernel
theorem drift74 : drift 75000 24618 2019925433 381793 5 901 75 5091 = 86198112269271094493790342764298 := by decide +kernel
theorem drift75 : drift 75000 24618 2019925433 386381 5 901 77 5018 = 86308046637391207662903638500512 := by decide +kernel
theorem drift76 : drift 75000 24618 2019925433 390969 5 901 79 4949 = 86435948041979622617690376914970 := by decide +kernel
theorem drift77 : drift 75000 24618 2019925433 393262 5 901 80 4916 = 86505909966411915490119441435924 := by decide +kernel
theorem drift78 : drift 75000 24618 2019925433 395557 5 901 81 4884 = 86580733570193553990817427825082 := by decide +kernel
theorem drift79 : drift 75000 24618 2019925433 420070 5 901 91 4617 = 88106875394966505975417714018804 := by decide +kernel
def b46 : Book := ⟨Grid.plan46,x75000_54946,4105,2019925433,901,3000,970,908,0,840,265642368307605701249768818785984,233863991549338920,185941429520924283242450024⟩
theorem c46 : b46.Checked := ⟨valid75000_54946,Grid.audit46,drift46,tail75000,by decide +kernel⟩
def b47 : Book := ⟨Grid.plan47,x75000_54946,4105,2019925433,901,3000,970,908,0,840,252135600577974685264338202521318,233863991549338920,165282980674098081516563894⟩
theorem c47 : b47.Checked := ⟨valid75000_54946,Grid.audit47,drift47,tail75000,by decide +kernel⟩
def b48 : Book := ⟨Grid.plan48,x75000_54946,4105,2019925433,901,3000,970,908,0,840,238628291337976012888876848781002,233863991549338920,149727177182008236635168760⟩
theorem c48 : b48.Checked := ⟨valid75000_54946,Grid.audit48,drift48,tail75000,by decide +kernel⟩
def b49 : Book := ⟨Grid.plan49,x75000_54946,4105,2019925433,901,3000,970,908,0,840,234348860273209883027212817592336,233863991549338920,150453866872368493352364160⟩
theorem c49 : b49.Checked := ⟨valid75000_54946,Grid.audit49,drift49,tail75000,by decide +kernel⟩
def b50 : Book := ⟨Grid.plan50,x75000_54946,4105,2019925433,901,3000,970,908,0,840,230069970718811409555579523879320,233863991549338920,141314466564883652189801392⟩
theorem c50 : b50.Checked := ⟨valid75000_54946,Grid.audit50,drift50,tail75000,by decide +kernel⟩
def b51 : Book := ⟨Grid.plan51,x75000_54946,4105,2019925433,901,3000,970,908,0,840,225791081164412936083946230166304,233863991549338920,138351553719568003205146976⟩
theorem c51 : b51.Checked := ⟨valid75000_54946,Grid.audit51,drift51,tail75000,by decide +kernel⟩
def b52 : Book := ⟨Grid.plan52,x75000_54946,4105,2019925433,901,3000,970,908,0,840,221511650099646806222282198977638,233863991549338920,133725022988848639545535514⟩
theorem c52 : b52.Checked := ⟨valid75000_54946,Grid.audit52,drift52,tail75000,by decide +kernel⟩
def b53 : Book := ⟨Grid.plan53,x75000_54946,4105,2019925433,901,3000,970,908,0,840,218386177628356443516119728399122,233863991549338920,138316201379806613647468446⟩
theorem c53 : b53.Checked := ⟨valid75000_54946,Grid.audit53,drift53,tail75000,by decide +kernel⟩
def b54 : Book := ⟨Grid.plan54,x75000_54946,4105,2019925433,901,3000,970,908,0,840,215260705157066080809957257820606,233863991549338920,145447924094563542282149004⟩
theorem c54 : b54.Checked := ⟨valid75000_54946,Grid.audit54,drift54,tail75000,by decide +kernel⟩
def b55 : Book := ⟨Grid.plan55,x75000_54946,4105,2019925433,901,3000,970,908,0,840,212135232685775718103794787242090,233863991549338920,150346717138094485972612968⟩
theorem c55 : b55.Checked := ⟨valid75000_54946,Grid.audit55,drift55,tail75000,by decide +kernel⟩
def b56 : Book := ⟨Grid.plan56,x75000_54946,4105,2019925433,901,3000,970,908,0,840,209009760214485355397632316663574,233863991549338920,156914200902883325620909916⟩
theorem c56 : b56.Checked := ⟨valid75000_54946,Grid.audit56,drift56,tail75000,by decide +kernel⟩
def b57 : Book := ⟨Grid.plan57,x75000_54946,4105,2019925433,901,3000,970,908,0,840,193195616808270461491229316654258,233863991549338920,138163669643805275899966050⟩
theorem c57 : b57.Checked := ⟨valid75000_54946,Grid.audit57,drift57,tail75000,by decide +kernel⟩
def b58 : Book := ⟨Grid.plan58,x75000_54946,4105,2019925433,901,3000,970,908,0,840,177381473402055567584826316644942,233863991549338920,124604247353469524717598636⟩
theorem c58 : b58.Checked := ⟨valid75000_54946,Grid.audit58,drift58,tail75000,by decide +kernel⟩
def b59 : Book := ⟨Grid.plan59,x75000_54946,4105,2019925433,901,3000,970,908,0,840,161566788485473017288392579159976,233863991549338920,106784141800448843289062160⟩
theorem c59 : b59.Checked := ⟨valid75000_54946,Grid.audit59,drift59,tail75000,by decide +kernel⟩
def b60 : Book := ⟨Grid.plan60,x75000_54946,4105,2019925433,901,3000,970,908,0,840,145752645079258123381989579150660,233863991549338920,95749120825325671735904840⟩
theorem c60 : b60.Checked := ⟨valid75000_54946,Grid.audit60,drift60,tail75000,by decide +kernel⟩
def b61 : Book := ⟨Grid.plan61,x75000_54946,4105,2019925433,901,3000,970,908,0,840,132580656127661076986808961710978,233863991549338920,89408754961580302900535016⟩
theorem c61 : b61.Checked := ⟨valid75000_54946,Grid.audit61,drift61,tail75000,by decide +kernel⟩
def b62 : Book := ⟨Grid.plan62,x75000_54946,4105,2019925433,901,3000,970,908,0,840,119408667176064030591628344271296,233863991549338920,86854775515500167689311288⟩
theorem c62 : b62.Checked := ⟨valid75000_54946,Grid.audit62,drift62,tail75000,by decide +kernel⟩
def b63 : Book := ⟨Grid.plan63,x75000_54946,4105,2019925433,901,3000,970,908,0,840,106244628561792699364224830524596,233863991549338920,88962621932134317600894944⟩
theorem c63 : b63.Checked := ⟨valid75000_54946,Grid.audit63,drift63,tail75000,by decide +kernel⟩
def b64 : Book := ⟨Grid.plan64,x75000_54946,4105,2019925433,901,3000,970,908,0,840,98595140444998643058061373635956,233863991549338920,99958488435619488868592672⟩
theorem c64 : b64.Checked := ⟨valid75000_54946,Grid.audit64,drift64,tail75000,by decide +kernel⟩
def b65 : Book := ⟨Grid.plan65,x75000_54946,4105,2019925433,901,3000,970,908,0,840,91512037526551268237188379465892,233863991549338920,110374566752911094673595520⟩
theorem c65 : b65.Checked := ⟨valid75000_54946,Grid.audit65,drift65,tail75000,by decide +kernel⟩
def b66 : Book := ⟨Grid.plan66,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86170221647538851816630591793828,233863991549338920,118301532315371616965620224⟩
theorem c66 : b66.Checked := ⟨valid75000_54946,Grid.audit66,drift66,tail75000,by decide +kernel⟩
def b67 : Book := ⟨Grid.plan67,x75000_54946,4105,2019925433,901,3000,970,908,0,840,77860549081838250703148041242432,233863991549338920,136540084603975653809002464⟩
theorem c67 : b67.Checked := ⟨valid75000_54946,Grid.audit67,drift67,tail75000,by decide +kernel⟩
def b68 : Book := ⟨Grid.plan68,x75000_54946,4105,2019925433,901,3000,970,908,0,840,87131758711792584836079593091504,233863991549338920,149325326599304672679017088⟩
theorem c68 : b68.Checked := ⟨valid75000_54946,Grid.audit68,drift68,tail75000,by decide +kernel⟩
def b69 : Book := ⟨Grid.plan69,x75000_54946,4105,2019925433,901,3000,970,908,0,840,83474365479157694960442072415566,233863991549338920,165192483797182852917451776⟩
theorem c69 : b69.Checked := ⟨valid75000_54946,Grid.audit69,drift69,tail75000,by decide +kernel⟩
def b70 : Book := ⟨Grid.plan70,x75000_54946,4105,2019925433,901,3000,970,908,0,840,81908538805836013171607007183696,233863991549338920,173475740195494189259987160⟩
theorem c70 : b70.Checked := ⟨valid75000_54946,Grid.audit70,drift70,tail75000,by decide +kernel⟩
def b71 : Book := ⟨Grid.plan71,x75000_54946,4105,2019925433,901,3000,970,908,0,840,83377466632168443228755278914984,233863991549338920,184231009352785944642666496⟩
theorem c71 : b71.Checked := ⟨valid75000_54946,Grid.audit71,drift71,tail75000,by decide +kernel⟩
def b72 : Book := ⟨Grid.plan72,x75000_54946,4105,2019925433,901,3000,970,908,0,840,84898657398070543421801539096488,233863991549338920,185152234391581725095585760⟩
theorem c72 : b72.Checked := ⟨valid75000_54946,Grid.audit72,drift72,tail75000,by decide +kernel⟩
def b73 : Book := ⟨Grid.plan73,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86106922293526234266683443438728,233863991549338920,190457093656197363458601600⟩
theorem c73 : b73.Checked := ⟨valid75000_54946,Grid.audit73,drift73,tail75000,by decide +kernel⟩
def b74 : Book := ⟨Grid.plan74,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86198112269271094493790342764298,233863991549338920,189625004215875228915114024⟩
theorem c74 : b74.Checked := ⟨valid75000_54946,Grid.audit74,drift74,tail75000,by decide +kernel⟩
def b75 : Book := ⟨Grid.plan75,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86308046637391207662903638500512,233863991549338920,190791031757905611779539824⟩
theorem c75 : b75.Checked := ⟨valid75000_54946,Grid.audit75,drift75,tail75000,by decide +kernel⟩
def b76 : Book := ⟨Grid.plan76,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86435948041979622617690376914970,233863991549338920,186803536334032935672965640⟩
theorem c76 : b76.Checked := ⟨valid75000_54946,Grid.audit76,drift76,tail75000,by decide +kernel⟩
def b77 : Book := ⟨Grid.plan77,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86505909966411915490119441435924,233863991549338920,186375760137154640610711504⟩
theorem c77 : b77.Checked := ⟨valid75000_54946,Grid.audit77,drift77,tail75000,by decide +kernel⟩
def b78 : Book := ⟨Grid.plan78,x75000_54946,4105,2019925433,901,3000,970,908,0,1050,86580733570193553990817427825082,233863991549338920,184159248723770468814684480⟩
theorem c78 : b78.Checked := ⟨valid75000_54946,Grid.audit78,drift78,tail75000,by decide +kernel⟩
def b79 : Book := ⟨Grid.plan79,x75000_54946,4105,2019925433,901,3000,970,908,0,1050,88106875394966505975417714018804,233863991549338920,190611407222771893193020416⟩
theorem c79 : b79.Checked := ⟨valid75000_54946,Grid.audit79,drift79,tail75000,by decide +kernel⟩
theorem col1_0 : Column 970 999 908 0 840 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c46) (Row.single c47)) (Row.extend 3 (Row.single c48) (Row.single c49))) (Row.extend 6 (Row.extend 5 (Row.single c50) (Row.single c51)) (Row.extend 7 (Row.single c52) (Row.single c53)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c54) (Row.single c55)) (Row.extend 11 (Row.single c56) (Row.single c57))) (Row.extend 14 (Row.extend 13 (Row.single c58) (Row.single c59)) (Row.extend 16 (Row.single c60) (Row.single c61))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c62) (Row.single c63)) (Row.extend 28 (Row.single c64) (Row.single c65))) (Row.extend 48 (Row.extend 40 (Row.single c66) (Row.single c67)) (Row.extend 56 (Row.single c68) (Row.single c69)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c70) (Row.single c71)) (Row.extend 72 (Row.single c72) (Row.single c73))) (Row.extend 78 (Row.extend 76 (Row.single c74) (Row.single c75)) (Row.extend 79 (Row.single c76) (Row.single c77)))))),
   (Row.extend 90 (Row.single c78) (Row.single c79))⟩
def b174 : Book := ⟨Grid.plan174,x75000_54946,4105,2019925433,901,3000,970,820,21,830,265642368307605701249768818785984,233863991549338920,206781625243163915698178536⟩
theorem c174 : b174.Checked := ⟨valid75000_54946,Grid.audit174,drift46,tail75000,by decide +kernel⟩
def b175 : Book := ⟨Grid.plan175,x75000_54946,4105,2019925433,901,3000,970,820,21,830,252135600577974685264338202521318,233863991549338920,188350458236066501186650760⟩
theorem c175 : b175.Checked := ⟨valid75000_54946,Grid.audit175,drift47,tail75000,by decide +kernel⟩
def b176 : Book := ⟨Grid.plan176,x75000_54946,4105,2019925433,901,3000,970,820,21,830,238628291337976012888876848781002,233863991549338920,171585659821797190117599512⟩
theorem c176 : b176.Checked := ⟨valid75000_54946,Grid.audit176,drift48,tail75000,by decide +kernel⟩
def b177 : Book := ⟨Grid.plan177,x75000_54946,4105,2019925433,901,3000,970,820,21,830,234348860273209883027212817592336,233863991549338920,171080950384537772506714592⟩
theorem c177 : b177.Checked := ⟨valid75000_54946,Grid.audit177,drift49,tail75000,by decide +kernel⟩
def b178 : Book := ⟨Grid.plan178,x75000_54946,4105,2019925433,901,3000,970,820,21,830,230069970718811409555579523879320,233863991549338920,161577394944191830220413376⟩
theorem c178 : b178.Checked := ⟨valid75000_54946,Grid.audit178,drift50,tail75000,by decide +kernel⟩
def b179 : Book := ⟨Grid.plan179,x75000_54946,4105,2019925433,901,3000,970,820,21,830,225791081164412936083946230166304,233863991549338920,156767868734333047506105664⟩
theorem c179 : b179.Checked := ⟨valid75000_54946,Grid.audit179,drift51,tail75000,by decide +kernel⟩
def b180 : Book := ⟨Grid.plan180,x75000_54946,4105,2019925433,901,3000,970,820,21,830,221511650099646806222282198977638,233863991549338920,152092814528066940284331460⟩
theorem c180 : b180.Checked := ⟨valid75000_54946,Grid.audit180,drift52,tail75000,by decide +kernel⟩
def b181 : Book := ⟨Grid.plan181,x75000_54946,4105,2019925433,901,3000,970,820,21,830,218386177628356443516119728399122,233863991549338920,157466000016635997642474880⟩
theorem c181 : b181.Checked := ⟨valid75000_54946,Grid.audit181,drift53,tail75000,by decide +kernel⟩
def b182 : Book := ⟨Grid.plan182,x75000_54946,4105,2019925433,901,3000,970,820,21,830,215260705157066080809957257820606,233863991549338920,162945778924865495006546176⟩
theorem c182 : b182.Checked := ⟨valid75000_54946,Grid.audit182,drift54,tail75000,by decide +kernel⟩
def b183 : Book := ⟨Grid.plan183,x75000_54946,4105,2019925433,901,3000,970,820,21,830,212135232685775718103794787242090,233863991549338920,168540263539772426152322196⟩
theorem c183 : b183.Checked := ⟨valid75000_54946,Grid.audit183,drift55,tail75000,by decide +kernel⟩
def b184 : Book := ⟨Grid.plan184,x75000_54946,4105,2019925433,901,3000,970,820,21,830,209009760214485355397632316663574,233863991549338920,174229411186603164769251464⟩
theorem c184 : b184.Checked := ⟨valid75000_54946,Grid.audit184,drift56,tail75000,by decide +kernel⟩
def b185 : Book := ⟨Grid.plan185,x75000_54946,4105,2019925433,901,3000,970,820,21,830,193195616808270461491229316654258,233863991549338920,156744413958476781432310928⟩
theorem c185 : b185.Checked := ⟨valid75000_54946,Grid.audit185,drift57,tail75000,by decide +kernel⟩
def b186 : Book := ⟨Grid.plan186,x75000_54946,4105,2019925433,901,3000,970,820,21,830,177381473402055567584826316644942,233863991549338920,143522766795791848330529216⟩
theorem c186 : b186.Checked := ⟨valid75000_54946,Grid.audit186,drift58,tail75000,by decide +kernel⟩
def b187 : Book := ⟨Grid.plan187,x75000_54946,4105,2019925433,901,3000,970,820,21,830,161566788485473017288392579159976,233863991549338920,122792722649759401744813472⟩
theorem c187 : b187.Checked := ⟨valid75000_54946,Grid.audit187,drift59,tail75000,by decide +kernel⟩
def b188 : Book := ⟨Grid.plan188,x75000_54946,4105,2019925433,901,3000,970,820,21,830,145752645079258123381989579150660,233863991549338920,111791095346420036031826512⟩
theorem c188 : b188.Checked := ⟨valid75000_54946,Grid.audit188,drift60,tail75000,by decide +kernel⟩
def b189 : Book := ⟨Grid.plan189,x75000_54946,4105,2019925433,901,3000,970,820,21,830,132580656127661076986808961710978,233863991549338920,105660044860753331064870544⟩
theorem c189 : b189.Checked := ⟨valid75000_54946,Grid.audit189,drift61,tail75000,by decide +kernel⟩
def b190 : Book := ⟨Grid.plan190,x75000_54946,4105,2019925433,901,3000,970,820,21,830,119408667176064030591628344271296,233863991549338920,101315745948455330268584832⟩
theorem c190 : b190.Checked := ⟨valid75000_54946,Grid.audit190,drift62,tail75000,by decide +kernel⟩
def b191 : Book := ⟨Grid.plan191,x75000_54946,4105,2019925433,901,3000,970,820,21,830,106244628561792699364224830524596,233863991549338920,102212808205270241199080544⟩
theorem c191 : b191.Checked := ⟨valid75000_54946,Grid.audit191,drift63,tail75000,by decide +kernel⟩
def b192 : Book := ⟨Grid.plan192,x75000_54946,4105,2019925433,901,3000,970,820,21,830,98595140444998643058061373635956,233863991549338920,113611781389843259874939456⟩
theorem c192 : b192.Checked := ⟨valid75000_54946,Grid.audit192,drift64,tail75000,by decide +kernel⟩
def b193 : Book := ⟨Grid.plan193,x75000_54946,4105,2019925433,901,3000,970,820,21,830,91512037526551268237188379465892,233863991549338920,118260514856518049482080320⟩
theorem c193 : b193.Checked := ⟨valid75000_54946,Grid.audit193,drift65,tail75000,by decide +kernel⟩
def b194 : Book := ⟨Grid.plan194,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86170221647538851816630591793828,233863991549338920,131437456234374130636680000⟩
theorem c194 : b194.Checked := ⟨valid75000_54946,Grid.audit194,drift66,tail75000,by decide +kernel⟩
def b195 : Book := ⟨Grid.plan195,x75000_54946,4105,2019925433,901,3000,970,820,21,830,77860549081838250703148041242432,233863991549338920,151043529905947848904410368⟩
theorem c195 : b195.Checked := ⟨valid75000_54946,Grid.audit195,drift67,tail75000,by decide +kernel⟩
def b196 : Book := ⟨Grid.plan196,x75000_54946,4105,2019925433,901,3000,970,820,21,830,87131758711792584836079593091504,233863991549338920,165370005123190331765327488⟩
theorem c196 : b196.Checked := ⟨valid75000_54946,Grid.audit196,drift68,tail75000,by decide +kernel⟩
def b197 : Book := ⟨Grid.plan197,x75000_54946,4105,2019925433,901,3000,970,820,21,830,83474365479157694960442072415566,233863991549338920,177008295794630464813011440⟩
theorem c197 : b197.Checked := ⟨valid75000_54946,Grid.audit197,drift69,tail75000,by decide +kernel⟩
def b198 : Book := ⟨Grid.plan198,x75000_54946,4105,2019925433,901,3000,970,820,21,830,81908538805836013171607007183696,233863991549338920,191778105666613515173462800⟩
theorem c198 : b198.Checked := ⟨valid75000_54946,Grid.audit198,drift70,tail75000,by decide +kernel⟩
def b199 : Book := ⟨Grid.plan199,x75000_54946,4105,2019925433,901,3000,970,820,21,830,83377466632168443228755278914984,233863991549338920,196549063434354548491599872⟩
theorem c199 : b199.Checked := ⟨valid75000_54946,Grid.audit199,drift71,tail75000,by decide +kernel⟩
def b200 : Book := ⟨Grid.plan200,x75000_54946,4105,2019925433,901,3000,970,820,21,830,84898657398070543421801539096488,233863991549338920,201793161012117970498501760⟩
theorem c200 : b200.Checked := ⟨valid75000_54946,Grid.audit200,drift72,tail75000,by decide +kernel⟩
def b201 : Book := ⟨Grid.plan201,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86106922293526234266683443438728,233863991549338920,203247624804353431705406080⟩
theorem c201 : b201.Checked := ⟨valid75000_54946,Grid.audit201,drift73,tail75000,by decide +kernel⟩
def b202 : Book := ⟨Grid.plan202,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86198112269271094493790342764298,233863991549338920,206792453842658057449329408⟩
theorem c202 : b202.Checked := ⟨valid75000_54946,Grid.audit202,drift74,tail75000,by decide +kernel⟩
def b203 : Book := ⟨Grid.plan203,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86308046637391207662903638500512,233863991549338920,203627535490312900767972864⟩
theorem c203 : b203.Checked := ⟨valid75000_54946,Grid.audit203,drift75,tail75000,by decide +kernel⟩
def b204 : Book := ⟨Grid.plan204,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86435948041979622617690376914970,233863991549338920,203975370069396344324781568⟩
theorem c204 : b204.Checked := ⟨valid75000_54946,Grid.audit204,drift76,tail75000,by decide +kernel⟩
def b205 : Book := ⟨Grid.plan205,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86505909966411915490119441435924,233863991549338920,199090886677639912959724368⟩
theorem c205 : b205.Checked := ⟨valid75000_54946,Grid.audit205,drift77,tail75000,by decide +kernel⟩
def b206 : Book := ⟨Grid.plan206,x75000_54946,4105,2019925433,901,3000,970,820,21,1050,86580733570193553990817427825082,233863991549338920,200310428569222405815879168⟩
theorem c206 : b206.Checked := ⟨valid75000_54946,Grid.audit206,drift78,tail75000,by decide +kernel⟩
def b207 : Book := ⟨Grid.plan207,x75000_54946,4105,2019925433,901,3000,970,820,21,1050,88106875394966505975417714018804,233863991549338920,200946521376940536216835200⟩
theorem c207 : b207.Checked := ⟨valid75000_54946,Grid.audit207,drift79,tail75000,by decide +kernel⟩
theorem col1_1 : Column 970 999 820 21 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c174) (Row.single c175)) (Row.extend 3 (Row.single c176) (Row.single c177))) (Row.extend 6 (Row.extend 5 (Row.single c178) (Row.single c179)) (Row.extend 7 (Row.single c180) (Row.single c181)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c182) (Row.single c183)) (Row.extend 11 (Row.single c184) (Row.single c185))) (Row.extend 14 (Row.extend 13 (Row.single c186) (Row.single c187)) (Row.extend 16 (Row.single c188) (Row.single c189))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c190) (Row.single c191)) (Row.extend 28 (Row.single c192) (Row.single c193))) (Row.extend 48 (Row.extend 40 (Row.single c194) (Row.single c195)) (Row.extend 56 (Row.single c196) (Row.single c197)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c198) (Row.single c199)) (Row.extend 72 (Row.single c200) (Row.single c201))) (Row.extend 78 (Row.extend 76 (Row.single c202) (Row.single c203)) (Row.extend 79 (Row.single c204) (Row.single c205)))))),
   (Row.extend 90 (Row.single c206) (Row.single c207))⟩
def b302 : Book := ⟨Grid.plan302,x75000_54946,4105,2019925433,901,3000,970,0,50,830,265642368307605701249768818785984,233863991549338920,228576964779898420338328256⟩
theorem c302 : b302.Checked := ⟨valid75000_54946,Grid.audit302,drift46,tail75000,by decide +kernel⟩
def b303 : Book := ⟨Grid.plan303,x75000_54946,4105,2019925433,901,3000,970,0,50,830,252135600577974685264338202521318,233863991549338920,204756835903498183146751392⟩
theorem c303 : b303.Checked := ⟨valid75000_54946,Grid.audit303,drift47,tail75000,by decide +kernel⟩
def b304 : Book := ⟨Grid.plan304,x75000_54946,4105,2019925433,901,3000,970,0,50,830,238628291337976012888876848781002,233863991549338920,187195331348807763261981120⟩
theorem c304 : b304.Checked := ⟨valid75000_54946,Grid.audit304,drift48,tail75000,by decide +kernel⟩
def b305 : Book := ⟨Grid.plan305,x75000_54946,4105,2019925433,901,3000,970,0,50,830,234348860273209883027212817592336,233863991549338920,186866299460889820324908544⟩
theorem c305 : b305.Checked := ⟨valid75000_54946,Grid.audit305,drift49,tail75000,by decide +kernel⟩
def b306 : Book := ⟨Grid.plan306,x75000_54946,4105,2019925433,901,3000,970,0,50,830,230069970718811409555579523879320,233863991549338920,177050551608347434011178688⟩
theorem c306 : b306.Checked := ⟨valid75000_54946,Grid.audit306,drift50,tail75000,by decide +kernel⟩
def b307 : Book := ⟨Grid.plan307,x75000_54946,4105,2019925433,901,3000,970,0,50,830,225791081164412936083946230166304,233863991549338920,172128887134831633739931520⟩
theorem c307 : b307.Checked := ⟨valid75000_54946,Grid.audit307,drift51,tail75000,by decide +kernel⟩
def b308 : Book := ⟨Grid.plan308,x75000_54946,4105,2019925433,901,3000,970,0,50,830,221511650099646806222282198977638,233863991549338920,167362894759884338109071904⟩
theorem c308 : b308.Checked := ⟨valid75000_54946,Grid.audit308,drift52,tail75000,by decide +kernel⟩
def b309 : Book := ⟨Grid.plan309,x75000_54946,4105,2019925433,901,3000,970,0,50,830,218386177628356443516119728399122,233863991549338920,173239961559067861622056480⟩
theorem c309 : b309.Checked := ⟨valid75000_54946,Grid.audit309,drift53,tail75000,by decide +kernel⟩
def b310 : Book := ⟨Grid.plan310,x75000_54946,4105,2019925433,901,3000,970,0,50,830,215260705157066080809957257820606,233863991549338920,179229869790036503354416416⟩
theorem c310 : b310.Checked := ⟨valid75000_54946,Grid.audit310,drift54,tail75000,by decide +kernel⟩
def b311 : Book := ⟨Grid.plan311,x75000_54946,4105,2019925433,901,3000,970,0,50,830,212135232685775718103794787242090,233863991549338920,185338629533421102931211936⟩
theorem c311 : b311.Checked := ⟨valid75000_54946,Grid.audit311,drift55,tail75000,by decide +kernel⟩
def b312 : Book := ⟨Grid.plan312,x75000_54946,4105,2019925433,901,3000,970,0,50,830,209009760214485355397632316663574,233863991549338920,191555078994345233385542464⟩
theorem c312 : b312.Checked := ⟨valid75000_54946,Grid.audit312,drift56,tail75000,by decide +kernel⟩
def b313 : Book := ⟨Grid.plan313,x75000_54946,4105,2019925433,901,3000,970,0,50,830,193195616808270461491229316654258,233863991549338920,168736671341287508353816768⟩
theorem c313 : b313.Checked := ⟨valid75000_54946,Grid.audit313,drift57,tail75000,by decide +kernel⟩
def b314 : Book := ⟨Grid.plan314,x75000_54946,4105,2019925433,901,3000,970,0,50,830,177381473402055567584826316644942,233863991549338920,152060867060032669826073728⟩
theorem c314 : b314.Checked := ⟨valid75000_54946,Grid.audit314,drift58,tail75000,by decide +kernel⟩
def b315 : Book := ⟨Grid.plan315,x75000_54946,4105,2019925433,901,3000,970,0,50,830,161566788485473017288392579159976,233863991549338920,139456134829880507278348416⟩
theorem c315 : b315.Checked := ⟨valid75000_54946,Grid.audit315,drift59,tail75000,by decide +kernel⟩
def b316 : Book := ⟨Grid.plan316,x75000_54946,4105,2019925433,901,3000,970,0,50,830,145752645079258123381989579150660,233863991549338920,121806141241619690046472960⟩
theorem c316 : b316.Checked := ⟨valid75000_54946,Grid.audit316,drift60,tail75000,by decide +kernel⟩
def b317 : Book := ⟨Grid.plan317,x75000_54946,4105,2019925433,901,3000,970,0,50,830,132580656127661076986808961710978,233863991549338920,112491274736179306358748896⟩
theorem c317 : b317.Checked := ⟨valid75000_54946,Grid.audit317,drift61,tail75000,by decide +kernel⟩
def b318 : Book := ⟨Grid.plan318,x75000_54946,4105,2019925433,901,3000,970,0,50,830,119408667176064030591628344271296,233863991549338920,107326979545495797044957888⟩
theorem c318 : b318.Checked := ⟨valid75000_54946,Grid.audit318,drift62,tail75000,by decide +kernel⟩
def b319 : Book := ⟨Grid.plan319,x75000_54946,4105,2019925433,901,3000,970,0,50,830,106244628561792699364224830524596,233863991549338920,112254121066751762126956032⟩
theorem c319 : b319.Checked := ⟨valid75000_54946,Grid.audit319,drift63,tail75000,by decide +kernel⟩
def b320 : Book := ⟨Grid.plan320,x75000_54946,4105,2019925433,901,3000,970,0,50,830,98595140444998643058061373635956,233863991549338920,113968820567742716000391296⟩
theorem c320 : b320.Checked := ⟨valid75000_54946,Grid.audit320,drift64,tail75000,by decide +kernel⟩
def b321 : Book := ⟨Grid.plan321,x75000_54946,4105,2019925433,901,3000,970,0,50,830,91512037526551268237188379465892,233863991549338920,129032494675944715171801024⟩
theorem c321 : b321.Checked := ⟨valid75000_54946,Grid.audit321,drift65,tail75000,by decide +kernel⟩
def b322 : Book := ⟨Grid.plan322,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86170221647538851816630591793828,233863991549338920,136560428815896869156448768⟩
theorem c322 : b322.Checked := ⟨valid75000_54946,Grid.audit322,drift66,tail75000,by decide +kernel⟩
def b323 : Book := ⟨Grid.plan323,x75000_54946,4105,2019925433,901,3000,970,0,50,830,77860549081838250703148041242432,233863991549338920,151762000170515905565609984⟩
theorem c323 : b323.Checked := ⟨valid75000_54946,Grid.audit323,drift67,tail75000,by decide +kernel⟩
def b324 : Book := ⟨Grid.plan324,x75000_54946,4105,2019925433,901,3000,970,0,50,830,87131758711792584836079593091504,233863991549338920,166260694828436244623826624⟩
theorem c324 : b324.Checked := ⟨valid75000_54946,Grid.audit324,drift68,tail75000,by decide +kernel⟩
def b325 : Book := ⟨Grid.plan325,x75000_54946,4105,2019925433,901,3000,970,0,50,830,83474365479157694960442072415566,233863991549338920,178048966782400613171580000⟩
theorem c325 : b325.Checked := ⟨valid75000_54946,Grid.audit325,drift69,tail75000,by decide +kernel⟩
def b326 : Book := ⟨Grid.plan326,x75000_54946,4105,2019925433,901,3000,970,0,50,830,81908538805836013171607007183696,233863991549338920,192961479202674667397250800⟩
theorem c326 : b326.Checked := ⟨valid75000_54946,Grid.audit326,drift70,tail75000,by decide +kernel⟩
def b327 : Book := ⟨Grid.plan327,x75000_54946,4105,2019925433,901,3000,970,0,50,830,83377466632168443228755278914984,233863991549338920,207330557644916340037085760⟩
theorem c327 : b327.Checked := ⟨valid75000_54946,Grid.audit327,drift71,tail75000,by decide +kernel⟩
def b328 : Book := ⟨Grid.plan328,x75000_54946,4105,2019925433,901,3000,970,0,50,830,84898657398070543421801539096488,233863991549338920,203121397286341885805829760⟩
theorem c328 : b328.Checked := ⟨valid75000_54946,Grid.audit328,drift72,tail75000,by decide +kernel⟩
def b329 : Book := ⟨Grid.plan329,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86106922293526234266683443438728,233863991549338920,214556130336808225486444000⟩
theorem c329 : b329.Checked := ⟨valid75000_54946,Grid.audit329,drift73,tail75000,by decide +kernel⟩
def b330 : Book := ⟨Grid.plan330,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86198112269271094493790342764298,233863991549338920,208218124241861551014031296⟩
theorem c330 : b330.Checked := ⟨valid75000_54946,Grid.audit330,drift74,tail75000,by decide +kernel⟩
def b331 : Book := ⟨Grid.plan331,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86308046637391207662903638500512,233863991549338920,211733089257655758045072512⟩
theorem c331 : b331.Checked := ⟨valid75000_54946,Grid.audit331,drift75,tail75000,by decide +kernel⟩
def b332 : Book := ⟨Grid.plan332,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86435948041979622617690376914970,233863991549338920,205428024106884626421749760⟩
theorem c332 : b332.Checked := ⟨valid75000_54946,Grid.audit332,drift76,tail75000,by decide +kernel⟩
def b333 : Book := ⟨Grid.plan333,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86505909966411915490119441435924,233863991549338920,207098988577134319573777408⟩
theorem c333 : b333.Checked := ⟨valid75000_54946,Grid.audit333,drift77,tail75000,by decide +kernel⟩
def b334 : Book := ⟨Grid.plan334,x75000_54946,4105,2019925433,901,3000,970,0,50,1050,86580733570193553990817427825082,233863991549338920,201729072806239068095363424⟩
theorem c334 : b334.Checked := ⟨valid75000_54946,Grid.audit334,drift78,tail75000,by decide +kernel⟩
def b335 : Book := ⟨Grid.plan335,x75000_54946,4105,2019925433,901,3000,970,0,50,1050,88106875394966505975417714018804,233863991549338920,202421559532578216995989440⟩
theorem c335 : b335.Checked := ⟨valid75000_54946,Grid.audit335,drift79,tail75000,by decide +kernel⟩
theorem col1_2 : Column 970 999 0 50 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c302) (Row.single c303)) (Row.extend 3 (Row.single c304) (Row.single c305))) (Row.extend 6 (Row.extend 5 (Row.single c306) (Row.single c307)) (Row.extend 7 (Row.single c308) (Row.single c309)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c310) (Row.single c311)) (Row.extend 11 (Row.single c312) (Row.single c313))) (Row.extend 14 (Row.extend 13 (Row.single c314) (Row.single c315)) (Row.extend 16 (Row.single c316) (Row.single c317))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c318) (Row.single c319)) (Row.extend 28 (Row.single c320) (Row.single c321))) (Row.extend 48 (Row.extend 40 (Row.single c322) (Row.single c323)) (Row.extend 56 (Row.single c324) (Row.single c325)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c326) (Row.single c327)) (Row.extend 72 (Row.single c328) (Row.single c329))) (Row.extend 78 (Row.extend 76 (Row.single c330) (Row.single c331)) (Row.extend 79 (Row.single c332) (Row.single c333)))))),
   (Row.extend 90 (Row.single c334) (Row.single c335))⟩
def b430 : Book := ⟨Grid.plan430,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,265642368307605701249768818785984,233863991549338920,221465413923852462391999424⟩
theorem c430 : b430.Checked := ⟨valid75000_54947,Grid.audit430,drift46,tail75000,by decide +kernel⟩
def b431 : Book := ⟨Grid.plan431,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,252135600577974685264338202521318,233863991549338920,198083294162834042885200768⟩
theorem c431 : b431.Checked := ⟨valid75000_54947,Grid.audit431,drift47,tail75000,by decide +kernel⟩
def b432 : Book := ⟨Grid.plan432,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,238628291337976012888876848781002,233863991549338920,180842254302152909025335416⟩
theorem c432 : b432.Checked := ⟨valid75000_54947,Grid.audit432,drift48,tail75000,by decide +kernel⟩
def b433 : Book := ⟨Grid.plan433,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,234348860273209883027212817592336,233863991549338920,180320596405865511362632832⟩
theorem c433 : b433.Checked := ⟨valid75000_54947,Grid.audit433,drift49,tail75000,by decide +kernel⟩
def b434 : Book := ⟨Grid.plan434,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,230069970718811409555579523879320,233863991549338920,170588916019963007921037472⟩
theorem c434 : b434.Checked := ⟨valid75000_54947,Grid.audit434,drift50,tail75000,by decide +kernel⟩
def b435 : Book := ⟨Grid.plan435,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,225791081164412936083946230166304,233863991549338920,165634339977513676709658368⟩
theorem c435 : b435.Checked := ⟨valid75000_54947,Grid.audit435,drift51,tail75000,by decide +kernel⟩
def b436 : Book := ⟨Grid.plan436,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,221511650099646806222282198977638,233863991549338920,160816317178816649141710584⟩
theorem c436 : b436.Checked := ⟨valid75000_54947,Grid.audit436,drift52,tail75000,by decide +kernel⟩
def b437 : Book := ⟨Grid.plan437,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,218386177628356443516119728399122,233863991549338920,166330014355899589685890936⟩
theorem c437 : b437.Checked := ⟨valid75000_54947,Grid.audit437,drift53,tail75000,by decide +kernel⟩
def b438 : Book := ⟨Grid.plan438,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,215260705157066080809957257820606,233863991549338920,171952009270025828272156664⟩
theorem c438 : b438.Checked := ⟨valid75000_54947,Grid.audit438,drift54,tail75000,by decide +kernel⟩
def b439 : Book := ⟨Grid.plan439,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,212135232685775718103794787242090,233863991549338920,177680434028209381584283976⟩
theorem c439 : b439.Checked := ⟨valid75000_54947,Grid.audit439,drift55,tail75000,by decide +kernel⟩
def b440 : Book := ⟨Grid.plan440,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,209009760214485355397632316663574,233863991549338920,183514205687931847206932104⟩
theorem c440 : b440.Checked := ⟨valid75000_54947,Grid.audit440,drift56,tail75000,by decide +kernel⟩
def b441 : Book := ⟨Grid.plan441,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,193195616808270461491229316654258,233863991549338920,161307106728393641612354112⟩
theorem c441 : b441.Checked := ⟨valid75000_54947,Grid.audit441,drift57,tail75000,by decide +kernel⟩
def b442 : Book := ⟨Grid.plan442,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,177381473402055567584826316644942,233863991549338920,151741172797449712668079168⟩
theorem c442 : b442.Checked := ⟨valid75000_54947,Grid.audit442,drift58,tail75000,by decide +kernel⟩
def b443 : Book := ⟨Grid.plan443,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,161566788485473017288392579159976,233863991549338920,128704148300729542976834560⟩
theorem c443 : b443.Checked := ⟨valid75000_54947,Grid.audit443,drift59,tail75000,by decide +kernel⟩
def b444 : Book := ⟨Grid.plan444,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,145752645079258123381989579150660,233863991549338920,115601046253729637542349040⟩
theorem c444 : b444.Checked := ⟨valid75000_54947,Grid.audit444,drift60,tail75000,by decide +kernel⟩
def b445 : Book := ⟨Grid.plan445,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,132580656127661076986808961710978,233863991549338920,112190006630268982162462176⟩
theorem c445 : b445.Checked := ⟨valid75000_54947,Grid.audit445,drift61,tail75000,by decide +kernel⟩
def b446 : Book := ⟨Grid.plan446,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,119408667176064030591628344271296,233863991549338920,107017321773571144789853888⟩
theorem c446 : b446.Checked := ⟨valid75000_54947,Grid.audit446,drift62,tail75000,by decide +kernel⟩
def b447 : Book := ⟨Grid.plan447,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,106244628561792699364224830524596,233863991549338920,105986122640450571093686272⟩
theorem c447 : b447.Checked := ⟨valid75000_54947,Grid.audit447,drift63,tail75000,by decide +kernel⟩
def b448 : Book := ⟨Grid.plan448,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,98595140444998643058061373635956,233863991549338920,113525486816512612137154496⟩
theorem c448 : b448.Checked := ⟨valid75000_54947,Grid.audit448,drift64,tail75000,by decide +kernel⟩
def b449 : Book := ⟨Grid.plan449,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,91512037526551268237188379465892,233863991549338920,128435509987730784337963840⟩
theorem c449 : b449.Checked := ⟨valid75000_54947,Grid.audit449,drift65,tail75000,by decide +kernel⟩
def b450 : Book := ⟨Grid.plan450,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86170221647538851816630591793828,233863991549338920,135873894102625748291346432⟩
theorem c450 : b450.Checked := ⟨valid75000_54947,Grid.audit450,drift66,tail75000,by decide +kernel⟩
def b451 : Book := ⟨Grid.plan451,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,77860549081838250703148041242432,233863991549338920,150874835374128841121401024⟩
theorem c451 : b451.Checked := ⟨valid75000_54947,Grid.audit451,drift67,tail75000,by decide +kernel⟩
def b452 : Book := ⟨Grid.plan452,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,87131758711792584836079593091504,233863991549338920,165160735205815928060904576⟩
theorem c452 : b452.Checked := ⟨valid75000_54947,Grid.audit452,drift68,tail75000,by decide +kernel⟩
def b453 : Book := ⟨Grid.plan453,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,83474365479157694960442072415566,233863991549338920,176764672633292645250530720⟩
theorem c453 : b453.Checked := ⟨valid75000_54947,Grid.audit453,drift69,tail75000,by decide +kernel⟩
def b454 : Book := ⟨Grid.plan454,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,81908538805836013171607007183696,233863991549338920,191491910058937325089381360⟩
theorem c454 : b454.Checked := ⟨valid75000_54947,Grid.audit454,drift70,tail75000,by decide +kernel⟩
def b455 : Book := ⟨Grid.plan455,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,83377466632168443228755278914984,233863991549338920,205678597613172011809145280⟩
theorem c455 : b455.Checked := ⟨valid75000_54947,Grid.audit455,drift71,tail75000,by decide +kernel⟩
def b456 : Book := ⟨Grid.plan456,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,84898657398070543421801539096488,233863991549338920,201478221235953071874390080⟩
theorem c456 : b456.Checked := ⟨valid75000_54947,Grid.audit456,drift72,tail75000,by decide +kernel⟩
def b457 : Book := ⟨Grid.plan457,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86106922293526234266683443438728,233863991549338920,212728477405675676383732640⟩
theorem c457 : b457.Checked := ⟨valid75000_54947,Grid.audit457,drift73,tail75000,by decide +kernel⟩
def b458 : Book := ⟨Grid.plan458,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86198112269271094493790342764298,233863991549338920,206451926483121618509933184⟩
theorem c458 : b458.Checked := ⟨valid75000_54947,Grid.audit458,drift74,tail75000,by decide +kernel⟩
def b459 : Book := ⟨Grid.plan459,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86308046637391207662903638500512,233863991549338920,209900447980532334685184448⟩
theorem c459 : b459.Checked := ⟨valid75000_54947,Grid.audit459,drift75,tail75000,by decide +kernel⟩
def b460 : Book := ⟨Grid.plan460,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86435948041979622617690376914970,233863991549338920,203637941892645067625939968⟩
theorem c460 : b460.Checked := ⟨valid75000_54947,Grid.audit460,drift76,tail75000,by decide +kernel⟩
def b461 : Book := ⟨Grid.plan461,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86505909966411915490119441435924,233863991549338920,205275927320304347481458176⟩
theorem c461 : b461.Checked := ⟨valid75000_54947,Grid.audit461,drift77,tail75000,by decide +kernel⟩
def b462 : Book := ⟨Grid.plan462,x75000_54947,4079,2019925433,901,3000,1000,0,0,1050,86580733570193553990817427825082,233863991549338920,199966149764967250831237632⟩
theorem c462 : b462.Checked := ⟨valid75000_54947,Grid.audit462,drift78,tail75000,by decide +kernel⟩
def b463 : Book := ⟨Grid.plan463,x75000_54947,4079,2019925433,901,3000,1000,0,0,1050,88106875394966505975417714018804,233863991549338920,217633643675752052919073248⟩
theorem c463 : b463.Checked := ⟨valid75000_54947,Grid.audit463,drift79,tail75000,by decide +kernel⟩
theorem col1_3 : Column 1000 1467 0 0 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c430) (Row.single c431)) (Row.extend 3 (Row.single c432) (Row.single c433))) (Row.extend 6 (Row.extend 5 (Row.single c434) (Row.single c435)) (Row.extend 7 (Row.single c436) (Row.single c437)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c438) (Row.single c439)) (Row.extend 11 (Row.single c440) (Row.single c441))) (Row.extend 14 (Row.extend 13 (Row.single c442) (Row.single c443)) (Row.extend 16 (Row.single c444) (Row.single c445))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c446) (Row.single c447)) (Row.extend 28 (Row.single c448) (Row.single c449))) (Row.extend 48 (Row.extend 40 (Row.single c450) (Row.single c451)) (Row.extend 56 (Row.single c452) (Row.single c453)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c454) (Row.single c455)) (Row.extend 72 (Row.single c456) (Row.single c457))) (Row.extend 78 (Row.extend 76 (Row.single c458) (Row.single c459)) (Row.extend 79 (Row.single c460) (Row.single c461)))))),
   (Row.extend 90 (Row.single c462) (Row.single c463))⟩
def b558 : Book := ⟨Grid.plan558,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,265642368307605701249768818785984,233863991549338920,311147731726192420788326000⟩
theorem c558 : b558.Checked := ⟨valid75000_54962,Grid.audit558,drift46,tail75000,by decide +kernel⟩
def b559 : Book := ⟨Grid.plan559,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,252135600577974685264338202521318,233863991549338920,282687810472421809591257840⟩
theorem c559 : b559.Checked := ⟨valid75000_54962,Grid.audit559,drift47,tail75000,by decide +kernel⟩
def b560 : Book := ⟨Grid.plan560,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,238628291337976012888876848781002,233863991549338920,261932971856795026224458616⟩
theorem c560 : b560.Checked := ⟨valid75000_54962,Grid.audit560,drift48,tail75000,by decide +kernel⟩
def b561 : Book := ⟨Grid.plan561,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,234348860273209883027212817592336,233863991549338920,264039529237978119684212096⟩
theorem c561 : b561.Checked := ⟨valid75000_54962,Grid.audit561,drift49,tail75000,by decide +kernel⟩
def b562 : Book := ⟨Grid.plan562,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,230069970718811409555579523879320,233863991549338920,253734725825896725844542464⟩
theorem c562 : b562.Checked := ⟨valid75000_54962,Grid.audit562,drift50,tail75000,by decide +kernel⟩
def b563 : Book := ⟨Grid.plan563,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,225791081164412936083946230166304,233863991549338920,249749146070311026314029376⟩
theorem c563 : b563.Checked := ⟨valid75000_54962,Grid.audit563,drift51,tail75000,by decide +kernel⟩
def b564 : Book := ⟨Grid.plan564,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,221511650099646806222282198977638,233863991549338920,245736377991215755630197216⟩
theorem c564 : b564.Checked := ⟨valid75000_54962,Grid.audit564,drift52,tail75000,by decide +kernel⟩
def b565 : Book := ⟨Grid.plan565,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,218386177628356443516119728399122,233863991549338920,256009501129303785257606184⟩
theorem c565 : b565.Checked := ⟨valid75000_54962,Grid.audit565,drift53,tail75000,by decide +kernel⟩
def b566 : Book := ⟨Grid.plan566,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,215260705157066080809957257820606,233863991549338920,266419241661666230955540728⟩
theorem c566 : b566.Checked := ⟨valid75000_54962,Grid.audit566,drift54,tail75000,by decide +kernel⟩
def b567 : Book := ⟨Grid.plan567,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,212135232685775718103794787242090,233863991549338920,277115524131448508648466576⟩
theorem c567 : b567.Checked := ⟨valid75000_54962,Grid.audit567,drift55,tail75000,by decide +kernel⟩
def b568 : Book := ⟨Grid.plan568,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,209009760214485355397632316663574,233863991549338920,288027697428681371817358408⟩
theorem c568 : b568.Checked := ⟨valid75000_54962,Grid.audit568,drift56,tail75000,by decide +kernel⟩
def b569 : Book := ⟨Grid.plan569,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,193195616808270461491229316654258,233863991549338920,258450575022743910185995832⟩
theorem c569 : b569.Checked := ⟨valid75000_54962,Grid.audit569,drift57,tail75000,by decide +kernel⟩
def b570 : Book := ⟨Grid.plan570,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,177381473402055567584826316644942,233863991549338920,236897945277597178345951560⟩
theorem c570 : b570.Checked := ⟨valid75000_54962,Grid.audit570,drift58,tail75000,by decide +kernel⟩
def b571 : Book := ⟨Grid.plan571,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,161566788485473017288392579159976,233863991549338920,205832545488480014509756768⟩
theorem c571 : b571.Checked := ⟨valid75000_54962,Grid.audit571,drift59,tail75000,by decide +kernel⟩
def b572 : Book := ⟨Grid.plan572,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,145752645079258123381989579150660,233863991549338920,198639381945083677260131344⟩
theorem c572 : b572.Checked := ⟨valid75000_54962,Grid.audit572,drift60,tail75000,by decide +kernel⟩
def b573 : Book := ⟨Grid.plan573,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,132580656127661076986808961710978,233863991549338920,188056298310250217865447416⟩
theorem c573 : b573.Checked := ⟨valid75000_54962,Grid.audit573,drift61,tail75000,by decide +kernel⟩
def b574 : Book := ⟨Grid.plan574,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,119408667176064030591628344271296,233863991549338920,183169438423809053467398592⟩
theorem c574 : b574.Checked := ⟨valid75000_54962,Grid.audit574,drift62,tail75000,by decide +kernel⟩
def b575 : Book := ⟨Grid.plan575,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,106244628561792699364224830524596,233863991549338920,189187953290677267194957520⟩
theorem c575 : b575.Checked := ⟨valid75000_54962,Grid.audit575,drift63,tail75000,by decide +kernel⟩
def b576 : Book := ⟨Grid.plan576,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,98595140444998643058061373635956,233863991549338920,188758173270097165864033472⟩
theorem c576 : b576.Checked := ⟨valid75000_54962,Grid.audit576,drift64,tail75000,by decide +kernel⟩
def b577 : Book := ⟨Grid.plan577,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,91512037526551268237188379465892,233863991549338920,193327492137110858228233504⟩
theorem c577 : b577.Checked := ⟨valid75000_54962,Grid.audit577,drift65,tail75000,by decide +kernel⟩
def b578 : Book := ⟨Grid.plan578,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86170221647538851816630591793828,233863991549338920,231163617254065783191409152⟩
theorem c578 : b578.Checked := ⟨valid75000_54962,Grid.audit578,drift66,tail75000,by decide +kernel⟩
def b579 : Book := ⟨Grid.plan579,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,77860549081838250703148041242432,233863991549338920,250195061794975129418764912⟩
theorem c579 : b579.Checked := ⟨valid75000_54962,Grid.audit579,drift67,tail75000,by decide +kernel⟩
def b580 : Book := ⟨Grid.plan580,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,87131758711792584836079593091504,233863991549338920,276285724842837466529650304⟩
theorem c580 : b580.Checked := ⟨valid75000_54962,Grid.audit580,drift68,tail75000,by decide +kernel⟩
def b581 : Book := ⟨Grid.plan581,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,83474365479157694960442072415566,233863991549338920,277385007996961705260201472⟩
theorem c581 : b581.Checked := ⟨valid75000_54962,Grid.audit581,drift69,tail75000,by decide +kernel⟩
def b582 : Book := ⟨Grid.plan582,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,81908538805836013171607007183696,233863991549338920,297890474202832238641672832⟩
theorem c582 : b582.Checked := ⟨valid75000_54962,Grid.audit582,drift70,tail75000,by decide +kernel⟩
def b583 : Book := ⟨Grid.plan583,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,83377466632168443228755278914984,233863991549338920,318941152229541263723076032⟩
theorem c583 : b583.Checked := ⟨valid75000_54962,Grid.audit583,drift71,tail75000,by decide +kernel⟩
def b584 : Book := ⟨Grid.plan584,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,84898657398070543421801539096488,233863991549338920,328047453761583312872369856⟩
theorem c584 : b584.Checked := ⟨valid75000_54962,Grid.audit584,drift72,tail75000,by decide +kernel⟩
def b585 : Book := ⟨Grid.plan585,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86106922293526234266683443438728,233863991549338920,330084661271903206991890560⟩
theorem c585 : b585.Checked := ⟨valid75000_54962,Grid.audit585,drift73,tail75000,by decide +kernel⟩
def b586 : Book := ⟨Grid.plan586,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86198112269271094493790342764298,233863991549338920,335683576292319343008728368⟩
theorem c586 : b586.Checked := ⟨valid75000_54962,Grid.audit586,drift74,tail75000,by decide +kernel⟩
def b587 : Book := ⟨Grid.plan587,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86308046637391207662903638500512,233863991549338920,341086235756922816633961152⟩
theorem c587 : b587.Checked := ⟨valid75000_54962,Grid.audit587,drift75,tail75000,by decide +kernel⟩
def b588 : Book := ⟨Grid.plan588,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86435948041979622617690376914970,233863991549338920,331891962364738419013077824⟩
theorem c588 : b588.Checked := ⟨valid75000_54962,Grid.audit588,drift76,tail75000,by decide +kernel⟩
def b589 : Book := ⟨Grid.plan589,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86505909966411915490119441435924,233863991549338920,334615670403610839560942592⟩
theorem c589 : b589.Checked := ⟨valid75000_54962,Grid.audit589,drift77,tail75000,by decide +kernel⟩
def b590 : Book := ⟨Grid.plan590,x75000_54962,3671,2019925433,901,3000,1468,0,0,1050,86580733570193553990817427825082,233863991549338920,293168064803963238630860208⟩
theorem c590 : b590.Checked := ⟨valid75000_54962,Grid.audit590,drift78,tail75000,by decide +kernel⟩
def b591 : Book := ⟨Grid.plan591,x75000_54962,3671,2019925433,901,3000,1468,0,0,1050,88106875394966505975417714018804,233863991549338920,318148731966235208251974720⟩
theorem c591 : b591.Checked := ⟨valid75000_54962,Grid.audit591,drift79,tail75000,by decide +kernel⟩
theorem col1_4 : Column 1468 5460 0 0 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c558) (Row.single c559)) (Row.extend 3 (Row.single c560) (Row.single c561))) (Row.extend 6 (Row.extend 5 (Row.single c562) (Row.single c563)) (Row.extend 7 (Row.single c564) (Row.single c565)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c566) (Row.single c567)) (Row.extend 11 (Row.single c568) (Row.single c569))) (Row.extend 14 (Row.extend 13 (Row.single c570) (Row.single c571)) (Row.extend 16 (Row.single c572) (Row.single c573))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c574) (Row.single c575)) (Row.extend 28 (Row.single c576) (Row.single c577))) (Row.extend 48 (Row.extend 40 (Row.single c578) (Row.single c579)) (Row.extend 56 (Row.single c580) (Row.single c581)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c582) (Row.single c583)) (Row.extend 72 (Row.single c584) (Row.single c585))) (Row.extend 78 (Row.extend 76 (Row.single c586) (Row.single c587)) (Row.extend 79 (Row.single c588) (Row.single c589)))))),
   (Row.extend 90 (Row.single c590) (Row.single c591))⟩
end Iris71.Geo.Radial.Quintic.Catalog
end AgMerge_QuinticBooks1

section AgMerge_QuinticBooks2
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Quintic.Catalog
open Atlas71.Physical.Mixed.Numeric
theorem tail52000 : depthTail 52000 17068 = 54041066286024870 := by decide +kernel
theorem drift80 : drift 52000 17068 1977094433 342646 5 3001 1 10401 = 41566048281004412302041467705448 := by decide +kernel
theorem drift81 : drift 52000 17068 1977094433 327876 5 3001 2 10401 = 39452867901138823064527943490384 := by decide +kernel
theorem drift82 : drift 52000 17068 1977094433 313107 5 3001 3 10401 = 37339809729648518845036946400552 := by decide +kernel
theorem drift83 : drift 52000 17068 1977094433 310153 5 3001 4 10401 = 36670643512150702561703933926800 := by decide +kernel
theorem drift84 : drift 52000 17068 1977094433 307199 5 3001 5 10401 = 36001477294652886278370921453048 := by decide +kernel
theorem drift85 : drift 52000 17068 1977094433 304246 5 3001 6 10401 = 35332433285530355013060436104528 := by decide +kernel
theorem drift86 : drift 52000 17068 1977094433 301292 5 3001 7 10401 = 34663267068032538729727423630776 := by decide +kernel
theorem drift87 : drift 52000 17068 1977094433 299815 5 3001 8 10401 = 34174602620830694065666975124688 := by decide +kernel
theorem drift88 : drift 52000 17068 1977094433 298338 5 3001 9 10401 = 33685938173628849401606526618600 := by decide +kernel
theorem drift89 : drift 52000 17068 1977094433 296861 5 3001 10 10401 = 33197273726427004737546078112512 := by decide +kernel
theorem drift90 : drift 52000 17068 1977094433 295384 5 3001 11 10401 = 32708609279225160073485629606424 := by decide +kernel
theorem drift91 : drift 52000 17068 1977094433 277661 5 3001 12 10401 = 30234547567142912615449504581264 := by decide +kernel
theorem drift92 : drift 52000 17068 1977094433 259938 5 3001 13 10401 = 27760485855060665157413379556104 := by decide +kernel
theorem drift93 : drift 52000 17068 1977094433 224492 5 3001 15 10401 = 22812362430896170241341129505784 := by decide +kernel
theorem drift94 : drift 52000 17068 1977094433 212677 5 3001 17 10401 = 20752145123091936215607375812856 := by decide +kernel
theorem drift95 : drift 52000 17068 1977094433 200861 5 3001 19 10401 = 18691805606912417171851094994696 := by decide +kernel
theorem drift96 : drift 52000 17068 1977094433 189046 5 3001 21 9003 = 16632909371665820486338680751380 := by decide +kernel
theorem drift97 : drift 52000 17068 1977094433 189046 5 3001 25 7562 = 15437419982968571683609063454604 := by decide +kernel
theorem drift98 : drift 52000 17068 1977094433 189046 5 3001 29 6519 = 14330172050479877482972951755696 := by decide +kernel
theorem drift99 : drift 52000 17068 1977094433 190523 5 3001 33 5774 = 13495095572733750752189682032106 := by decide +kernel
theorem drift100 : drift 52000 17068 1977094433 194461 5 3001 41 4743 = 12195609584901056331178015968822 := by decide +kernel
theorem drift101 : drift 52000 17068 1977094433 223384 5 3001 49 4559 = 13648215476535075578092249401480 := by decide +kernel
theorem drift102 : drift 52000 17068 1977094433 231581 5 3001 57 4063 = 13076501193376228795380734970342 := by decide +kernel
theorem drift103 : drift 52000 17068 1977094433 244430 5 3001 65 3761 = 13061987155614586435117008692760 := by decide +kernel
theorem drift104 : drift 52000 17068 1977094433 253292 5 3001 69 3671 = 13300564763359785256146936581724 := by decide +kernel
theorem drift105 : drift 52000 17068 1977094433 261528 5 3001 73 3583 = 13490067339690966264519787072896 := by decide +kernel
theorem drift106 : drift 52000 17068 1977094433 267891 5 3001 77 3480 = 13521861823759345828301921929458 := by decide +kernel
theorem drift107 : drift 52000 17068 1977094433 271072 5 3001 79 3432 = 13542019803047598978014765512236 := by decide +kernel
theorem drift108 : drift 52000 17068 1977094433 274253 5 3001 81 3386 = 13564817530827727711233761922456 := by decide +kernel
theorem drift109 : drift 52000 17068 1977094433 291249 5 3001 91 3201 = 13804429256287730454606296192640 := by decide +kernel
def b80 : Book := ⟨Grid.plan80,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,41566048281004412302041467705448,54041066286024870,28538488448603922692880444⟩
theorem c80 : b80.Checked := ⟨valid52000_38096,Grid.audit80,drift80,tail52000,by decide +kernel⟩
def b81 : Book := ⟨Grid.plan81,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,39452867901138823064527943490384,54041066286024870,25443366352648266564182976⟩
theorem c81 : b81.Checked := ⟨valid52000_38096,Grid.audit81,drift81,tail52000,by decide +kernel⟩
def b82 : Book := ⟨Grid.plan82,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,37339809729648518845036946400552,54041066286024870,23376627326761053709456950⟩
theorem c82 : b82.Checked := ⟨valid52000_38096,Grid.audit82,drift82,tail52000,by decide +kernel⟩
def b83 : Book := ⟨Grid.plan83,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,36670643512150702561703933926800,54041066286024870,23153671758473526605598778⟩
theorem c83 : b83.Checked := ⟨valid52000_38096,Grid.audit83,drift83,tail52000,by decide +kernel⟩
def b84 : Book := ⟨Grid.plan84,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,36001477294652886278370921453048,54041066286024870,21879638469071223053175114⟩
theorem c84 : b84.Checked := ⟨valid52000_38096,Grid.audit84,drift84,tail52000,by decide +kernel⟩
def b85 : Book := ⟨Grid.plan85,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,35332433285530355013060436104528,54041066286024870,21475486615087544811026924⟩
theorem c85 : b85.Checked := ⟨valid52000_38096,Grid.audit85,drift85,tail52000,by decide +kernel⟩
def b86 : Book := ⟨Grid.plan86,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,34663267068032538729727423630776,54041066286024870,20533640259619858134017064⟩
theorem c86 : b86.Checked := ⟨valid52000_38096,Grid.audit86,drift86,tail52000,by decide +kernel⟩
def b87 : Book := ⟨Grid.plan87,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,34174602620830694065666975124688,54041066286024870,21270951027322741507934648⟩
theorem c87 : b87.Checked := ⟨valid52000_38096,Grid.audit87,drift87,tail52000,by decide +kernel⟩
def b88 : Book := ⟨Grid.plan88,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,33685938173628849401606526618600,54041066286024870,22023041267316311134092794⟩
theorem c88 : b88.Checked := ⟨valid52000_38096,Grid.audit88,drift88,tail52000,by decide +kernel⟩
def b89 : Book := ⟨Grid.plan89,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,33197273726427004737546078112512,54041066286024870,22791063227513228762546142⟩
theorem c89 : b89.Checked := ⟨valid52000_38096,Grid.audit89,drift89,tail52000,by decide +kernel⟩
def b90 : Book := ⟨Grid.plan90,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,32708609279225160073485629606424,54041066286024870,23573971876159612298120010⟩
theorem c90 : b90.Checked := ⟨valid52000_38096,Grid.audit90,drift90,tail52000,by decide +kernel⟩
def b91 : Book := ⟨Grid.plan91,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,30234547567142912615449504581264,54041066286024870,22097607327602484217617728⟩
theorem c91 : b91.Checked := ⟨valid52000_38096,Grid.audit91,drift91,tail52000,by decide +kernel⟩
def b92 : Book := ⟨Grid.plan92,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,27760485855060665157413379556104,54041066286024870,19527759151429998712465902⟩
theorem c92 : b92.Checked := ⟨valid52000_38096,Grid.audit92,drift92,tail52000,by decide +kernel⟩
def b93 : Book := ⟨Grid.plan93,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,22812362430896170241341129505784,54041066286024870,14978559652278155902036248⟩
theorem c93 : b93.Checked := ⟨valid52000_38096,Grid.audit93,drift93,tail52000,by decide +kernel⟩
def b94 : Book := ⟨Grid.plan94,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,20752145123091936215607375812856,54041066286024870,13828026519793667124978056⟩
theorem c94 : b94.Checked := ⟨valid52000_38096,Grid.audit94,drift94,tail52000,by decide +kernel⟩
def b95 : Book := ⟨Grid.plan95,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,18691805606912417171851094994696,54041066286024870,13632752127112577057715648⟩
theorem c95 : b95.Checked := ⟨valid52000_38096,Grid.audit95,drift95,tail52000,by decide +kernel⟩
def b96 : Book := ⟨Grid.plan96,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,16632909371665820486338680751380,54041066286024870,13812667556143989024645240⟩
theorem c96 : b96.Checked := ⟨valid52000_38096,Grid.audit96,drift96,tail52000,by decide +kernel⟩
def b97 : Book := ⟨Grid.plan97,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,15437419982968571683609063454604,54041066286024870,14520943794533521543884576⟩
theorem c97 : b97.Checked := ⟨valid52000_38096,Grid.audit97,drift97,tail52000,by decide +kernel⟩
def b98 : Book := ⟨Grid.plan98,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,14330172050479877482972951755696,54041066286024870,16779688308348796185649952⟩
theorem c98 : b98.Checked := ⟨valid52000_38096,Grid.audit98,drift98,tail52000,by decide +kernel⟩
def b99 : Book := ⟨Grid.plan99,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13495095572733750752189682032106,54041066286024870,18215616968290002277360064⟩
theorem c99 : b99.Checked := ⟨valid52000_38096,Grid.audit99,drift99,tail52000,by decide +kernel⟩
def b100 : Book := ⟨Grid.plan100,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,12195609584901056331178015968822,54041066286024870,20592740983526899334410060⟩
theorem c100 : b100.Checked := ⟨valid52000_38096,Grid.audit100,drift100,tail52000,by decide +kernel⟩
def b101 : Book := ⟨Grid.plan101,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13648215476535075578092249401480,54041066286024870,22649610968319871717856192⟩
theorem c101 : b101.Checked := ⟨valid52000_38096,Grid.audit101,drift101,tail52000,by decide +kernel⟩
def b102 : Book := ⟨Grid.plan102,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13076501193376228795380734970342,54041066286024870,25831654734045472850293696⟩
theorem c102 : b102.Checked := ⟨valid52000_38096,Grid.audit102,drift102,tail52000,by decide +kernel⟩
def b103 : Book := ⟨Grid.plan103,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13061987155614586435117008692760,54041066286024870,28263103050915490739311104⟩
theorem c103 : b103.Checked := ⟨valid52000_38096,Grid.audit103,drift103,tail52000,by decide +kernel⟩
def b104 : Book := ⟨Grid.plan104,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13300564763359785256146936581724,54041066286024870,28898995377665944732067712⟩
theorem c104 : b104.Checked := ⟨valid52000_38096,Grid.audit104,drift104,tail52000,by decide +kernel⟩
def b105 : Book := ⟨Grid.plan105,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13490067339690966264519787072896,54041066286024870,29840621658550812517770320⟩
theorem c105 : b105.Checked := ⟨valid52000_38096,Grid.audit105,drift105,tail52000,by decide +kernel⟩
def b106 : Book := ⟨Grid.plan106,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13521861823759345828301921929458,54041066286024870,28937548797125116549933560⟩
theorem c106 : b106.Checked := ⟨valid52000_38096,Grid.audit106,drift106,tail52000,by decide +kernel⟩
def b107 : Book := ⟨Grid.plan107,x52000_38096,2845,1977094433,3001,6000,970,908,0,889,13542019803047598978014765512236,54041066286024870,28838162458804922661224192⟩
theorem c107 : b107.Checked := ⟨valid52000_38096,Grid.audit107,drift107,tail52000,by decide +kernel⟩
def b108 : Book := ⟨Grid.plan108,x52000_38096,2845,1977094433,3001,6000,970,908,0,1050,13564817530827727711233761922456,54041066286024870,28772959723966019844312352⟩
theorem c108 : b108.Checked := ⟨valid52000_38096,Grid.audit108,drift108,tail52000,by decide +kernel⟩
def b109 : Book := ⟨Grid.plan109,x52000_38096,2845,1977094433,3001,6000,970,908,0,1050,13804429256287730454606296192640,54041066286024870,29823149828623800403888700⟩
theorem c109 : b109.Checked := ⟨valid52000_38096,Grid.audit109,drift109,tail52000,by decide +kernel⟩
theorem col2_0 : Column 970 999 908 0 889 3001 6000 :=
  ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c80) (Row.extend 2 (Row.single c81) (Row.single c82))) (Row.extend 5 (Row.extend 4 (Row.single c83) (Row.single c84)) (Row.extend 6 (Row.single c85) (Row.single c86)))) (Row.extend 10 (Row.extend 8 (Row.single c87) (Row.extend 9 (Row.single c88) (Row.single c89))) (Row.extend 12 (Row.extend 11 (Row.single c90) (Row.single c91)) (Row.extend 14 (Row.single c92) (Row.single c93))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c94) (Row.extend 20 (Row.single c95) (Row.single c96))) (Row.extend 32 (Row.extend 28 (Row.single c97) (Row.single c98)) (Row.extend 40 (Row.single c99) (Row.single c100)))) (Row.extend 68 (Row.extend 56 (Row.single c101) (Row.extend 64 (Row.single c102) (Row.single c103))) (Row.extend 76 (Row.extend 72 (Row.single c104) (Row.single c105)) (Row.extend 78 (Row.single c106) (Row.single c107)))))),
   (Row.extend 90 (Row.single c108) (Row.single c109))⟩
def b208 : Book := ⟨Grid.plan208,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,41566048281004412302041467705448,54041066286024870,32328298682068209559217184⟩
theorem c208 : b208.Checked := ⟨valid52000_38096,Grid.audit208,drift80,tail52000,by decide +kernel⟩
def b209 : Book := ⟨Grid.plan209,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,39452867901138823064527943490384,54041066286024870,28994728149145193921763992⟩
theorem c209 : b209.Checked := ⟨valid52000_38096,Grid.audit209,drift81,tail52000,by decide +kernel⟩
def b210 : Book := ⟨Grid.plan210,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,37339809729648518845036946400552,54041066286024870,26769935340181185080081596⟩
theorem c210 : b210.Checked := ⟨valid52000_38096,Grid.audit210,drift82,tail52000,by decide +kernel⟩
def b211 : Book := ⟨Grid.plan211,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,36670643512150702561703933926800,54041066286024870,26349838849706071094682856⟩
theorem c211 : b211.Checked := ⟨valid52000_38096,Grid.audit211,drift83,tail52000,by decide +kernel⟩
def b212 : Book := ⟨Grid.plan212,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,36001477294652886278370921453048,54041066286024870,24903797547993142772623688⟩
theorem c212 : b212.Checked := ⟨valid52000_38096,Grid.audit212,drift84,tail52000,by decide +kernel⟩
def b213 : Book := ⟨Grid.plan213,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,35332433285530355013060436104528,54041066286024870,24516241605858848838366552⟩
theorem c213 : b213.Checked := ⟨valid52000_38096,Grid.audit213,drift85,tail52000,by decide +kernel⟩
def b214 : Book := ⟨Grid.plan214,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,34663267068032538729727423630776,54041066286024870,23142816813586549648447520⟩
theorem c214 : b214.Checked := ⟨valid52000_38096,Grid.audit214,drift86,tail52000,by decide +kernel⟩
def b215 : Book := ⟨Grid.plan215,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,34174602620830694065666975124688,54041066286024870,23973521560546529471395356⟩
theorem c215 : b215.Checked := ⟨valid52000_38096,Grid.audit215,drift87,tail52000,by decide +kernel⟩
def b216 : Book := ⟨Grid.plan216,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,33685938173628849401606526618600,54041066286024870,24819629520267085224454424⟩
theorem c216 : b216.Checked := ⟨valid52000_38096,Grid.audit216,drift88,tail52000,by decide +kernel⟩
def b217 : Book := ⟨Grid.plan217,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,33197273726427004737546078112512,54041066286024870,25683512605632485845750496⟩
theorem c217 : b217.Checked := ⟨valid52000_38096,Grid.audit217,drift89,tail52000,by decide +kernel⟩
def b218 : Book := ⟨Grid.plan218,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,32708609279225160073485629606424,54041066286024870,26564533011967681107885560⟩
theorem c218 : b218.Checked := ⟨valid52000_38096,Grid.audit218,drift90,tail52000,by decide +kernel⟩
def b219 : Book := ⟨Grid.plan219,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,30234547567142912615449504581264,54041066286024870,24267092327729496707427376⟩
theorem c219 : b219.Checked := ⟨valid52000_38096,Grid.audit219,drift91,tail52000,by decide +kernel⟩
def b220 : Book := ⟨Grid.plan220,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,27760485855060665157413379556104,54041066286024870,22227314552668539440078268⟩
theorem c220 : b220.Checked := ⟨valid52000_38096,Grid.audit220,drift92,tail52000,by decide +kernel⟩
def b221 : Book := ⟨Grid.plan221,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,22812362430896170241341129505784,54041066286024870,16873802910029180170909184⟩
theorem c221 : b221.Checked := ⟨valid52000_38096,Grid.audit221,drift93,tail52000,by decide +kernel⟩
def b222 : Book := ⟨Grid.plan222,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,20752145123091936215607375812856,54041066286024870,16160774991260282598656364⟩
theorem c222 : b222.Checked := ⟨valid52000_38096,Grid.audit222,drift94,tail52000,by decide +kernel⟩
def b223 : Book := ⟨Grid.plan223,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,18691805606912417171851094994696,54041066286024870,15961049197511722297292696⟩
theorem c223 : b223.Checked := ⟨valid52000_38096,Grid.audit223,drift95,tail52000,by decide +kernel⟩
def b224 : Book := ⟨Grid.plan224,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,16632909371665820486338680751380,54041066286024870,15340242522446688923848640⟩
theorem c224 : b224.Checked := ⟨valid52000_38096,Grid.audit224,drift96,tail52000,by decide +kernel⟩
def b225 : Book := ⟨Grid.plan225,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,15437419982968571683609063454604,54041066286024870,17230257801839304106420416⟩
theorem c225 : b225.Checked := ⟨valid52000_38096,Grid.audit225,drift97,tail52000,by decide +kernel⟩
def b226 : Book := ⟨Grid.plan226,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,14330172050479877482972951755696,54041066286024870,18236229915915641878433856⟩
theorem c226 : b226.Checked := ⟨valid52000_38096,Grid.audit226,drift98,tail52000,by decide +kernel⟩
def b227 : Book := ⟨Grid.plan227,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13495095572733750752189682032106,54041066286024870,20337272424867935633076672⟩
theorem c227 : b227.Checked := ⟨valid52000_38096,Grid.audit227,drift99,tail52000,by decide +kernel⟩
def b228 : Book := ⟨Grid.plan228,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,12195609584901056331178015968822,54041066286024870,22916027501867809855630560⟩
theorem c228 : b228.Checked := ⟨valid52000_38096,Grid.audit228,drift100,tail52000,by decide +kernel⟩
def b229 : Book := ⟨Grid.plan229,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13648215476535075578092249401480,54041066286024870,25216536110987520752787712⟩
theorem c229 : b229.Checked := ⟨valid52000_38096,Grid.audit229,drift101,tail52000,by decide +kernel⟩
def b230 : Book := ⟨Grid.plan230,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13076501193376228795380734970342,54041066286024870,28624391651204727272224256⟩
theorem c230 : b230.Checked := ⟨valid52000_38096,Grid.audit230,drift102,tail52000,by decide +kernel⟩
def b231 : Book := ⟨Grid.plan231,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13061987155614586435117008692760,54041066286024870,29830858081519155914611232⟩
theorem c231 : b231.Checked := ⟨valid52000_38096,Grid.audit231,drift103,tail52000,by decide +kernel⟩
def b232 : Book := ⟨Grid.plan232,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13300564763359785256146936581724,54041066286024870,30994229435416085370183456⟩
theorem c232 : b232.Checked := ⟨valid52000_38096,Grid.audit232,drift104,tail52000,by decide +kernel⟩
def b233 : Book := ⟨Grid.plan233,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13490067339690966264519787072896,54041066286024870,32550168275524304965345344⟩
theorem c233 : b233.Checked := ⟨valid52000_38096,Grid.audit233,drift105,tail52000,by decide +kernel⟩
def b234 : Book := ⟨Grid.plan234,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13521861823759345828301921929458,54041066286024870,32056405482635013494073024⟩
theorem c234 : b234.Checked := ⟨valid52000_38096,Grid.audit234,drift106,tail52000,by decide +kernel⟩
def b235 : Book := ⟨Grid.plan235,x52000_38096,2845,1977094433,3001,6000,970,820,21,870,13542019803047598978014765512236,54041066286024870,31539462155779196302838016⟩
theorem c235 : b235.Checked := ⟨valid52000_38096,Grid.audit235,drift107,tail52000,by decide +kernel⟩
def b236 : Book := ⟨Grid.plan236,x52000_38096,2845,1977094433,3001,6000,970,820,21,1050,13564817530827727711233761922456,54041066286024870,30320362057782884910307392⟩
theorem c236 : b236.Checked := ⟨valid52000_38096,Grid.audit236,drift108,tail52000,by decide +kernel⟩
def b237 : Book := ⟨Grid.plan237,x52000_38096,2845,1977094433,3001,6000,970,820,21,1050,13804429256287730454606296192640,54041066286024870,31910445806897713472374440⟩
theorem c237 : b237.Checked := ⟨valid52000_38096,Grid.audit237,drift109,tail52000,by decide +kernel⟩
theorem col2_1 : Column 970 999 820 21 870 3001 6000 :=
  ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c208) (Row.extend 2 (Row.single c209) (Row.single c210))) (Row.extend 5 (Row.extend 4 (Row.single c211) (Row.single c212)) (Row.extend 6 (Row.single c213) (Row.single c214)))) (Row.extend 10 (Row.extend 8 (Row.single c215) (Row.extend 9 (Row.single c216) (Row.single c217))) (Row.extend 12 (Row.extend 11 (Row.single c218) (Row.single c219)) (Row.extend 14 (Row.single c220) (Row.single c221))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c222) (Row.extend 20 (Row.single c223) (Row.single c224))) (Row.extend 32 (Row.extend 28 (Row.single c225) (Row.single c226)) (Row.extend 40 (Row.single c227) (Row.single c228)))) (Row.extend 68 (Row.extend 56 (Row.single c229) (Row.extend 64 (Row.single c230) (Row.single c231))) (Row.extend 76 (Row.extend 72 (Row.single c232) (Row.single c233)) (Row.extend 78 (Row.single c234) (Row.single c235)))))),
   (Row.extend 90 (Row.single c236) (Row.single c237))⟩
def b336 : Book := ⟨Grid.plan336,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,41566048281004412302041467705448,54041066286024870,35995324180128287864361120⟩
theorem c336 : b336.Checked := ⟨valid52000_38096,Grid.audit336,drift80,tail52000,by decide +kernel⟩
def b337 : Book := ⟨Grid.plan337,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,39452867901138823064527943490384,54041066286024870,32287579125442486289818848⟩
theorem c337 : b337.Checked := ⟨valid52000_38096,Grid.audit337,drift81,tail52000,by decide +kernel⟩
def b338 : Book := ⟨Grid.plan338,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,37339809729648518845036946400552,54041066286024870,29923137819894853115482968⟩
theorem c338 : b338.Checked := ⟨valid52000_38096,Grid.audit338,drift82,tail52000,by decide +kernel⟩
def b339 : Book := ⟨Grid.plan339,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,36670643512150702561703933926800,54041066286024870,29508054118033031985868944⟩
theorem c339 : b339.Checked := ⟨valid52000_38096,Grid.audit339,drift83,tail52000,by decide +kernel⟩
def b340 : Book := ⟨Grid.plan340,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,36001477294652886278370921453048,54041066286024870,27997132377066739436329464⟩
theorem c340 : b340.Checked := ⟨valid52000_38096,Grid.audit340,drift84,tail52000,by decide +kernel⟩
def b341 : Book := ⟨Grid.plan341,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,35332433285530355013060436104528,54041066286024870,27609428440238600392266912⟩
theorem c341 : b341.Checked := ⟨valid52000_38096,Grid.audit341,drift85,tail52000,by decide +kernel⟩
def b342 : Book := ⟨Grid.plan342,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,34663267068032538729727423630776,54041066286024870,26162944770136978729756368⟩
theorem c342 : b342.Checked := ⟨valid52000_38096,Grid.audit342,drift86,tail52000,by decide +kernel⟩
def b343 : Book := ⟨Grid.plan343,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,34174602620830694065666975124688,54041066286024870,27081384102089299535502600⟩
theorem c343 : b343.Checked := ⟨valid52000_38096,Grid.audit343,drift87,tail52000,by decide +kernel⟩
def b344 : Book := ⟨Grid.plan344,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,33685938173628849401606526618600,54041066286024870,28020200351591777946857328⟩
theorem c344 : b344.Checked := ⟨valid52000_38096,Grid.audit344,drift88,tail52000,by decide +kernel⟩
def b345 : Book := ⟨Grid.plan345,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,33197273726427004737546078112512,54041066286024870,28974640211078045871657648⟩
theorem c345 : b345.Checked := ⟨valid52000_38096,Grid.audit345,drift89,tail52000,by decide +kernel⟩
def b346 : Book := ⟨Grid.plan346,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,32708609279225160073485629606424,54041066286024870,29949211436642523179104848⟩
theorem c346 : b346.Checked := ⟨valid52000_38096,Grid.audit346,drift90,tail52000,by decide +kernel⟩
def b347 : Book := ⟨Grid.plan347,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,30234547567142912615449504581264,54041066286024870,27462881126131681613100576⟩
theorem c347 : b347.Checked := ⟨valid52000_38096,Grid.audit347,drift91,tail52000,by decide +kernel⟩
def b348 : Book := ⟨Grid.plan348,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,27760485855060665157413379556104,54041066286024870,25142466880658793217467168⟩
theorem c348 : b348.Checked := ⟨valid52000_38096,Grid.audit348,drift92,tail52000,by decide +kernel⟩
def b349 : Book := ⟨Grid.plan349,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,22812362430896170241341129505784,54041066286024870,19408072329630482669356080⟩
theorem c349 : b349.Checked := ⟨valid52000_38096,Grid.audit349,drift93,tail52000,by decide +kernel⟩
def b350 : Book := ⟨Grid.plan350,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,20752145123091936215607375812856,54041066286024870,17700608956044858557974512⟩
theorem c350 : b350.Checked := ⟨valid52000_38096,Grid.audit350,drift94,tail52000,by decide +kernel⟩
def b351 : Book := ⟨Grid.plan351,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,18691805606912417171851094994696,54041066286024870,16909039524823342447590816⟩
theorem c351 : b351.Checked := ⟨valid52000_38096,Grid.audit351,drift95,tail52000,by decide +kernel⟩
def b352 : Book := ⟨Grid.plan352,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,16632909371665820486338680751380,54041066286024870,17704676840162466321534176⟩
theorem c352 : b352.Checked := ⟨valid52000_38096,Grid.audit352,drift96,tail52000,by decide +kernel⟩
def b353 : Book := ⟨Grid.plan353,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,15437419982968571683609063454604,54041066286024870,17285179721995851956784864⟩
theorem c353 : b353.Checked := ⟨valid52000_38096,Grid.audit353,drift97,tail52000,by decide +kernel⟩
def b354 : Book := ⟨Grid.plan354,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,14330172050479877482972951755696,54041066286024870,19911095707315005820248064⟩
theorem c354 : b354.Checked := ⟨valid52000_38096,Grid.audit354,drift98,tail52000,by decide +kernel⟩
def b355 : Book := ⟨Grid.plan355,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13495095572733750752189682032106,54041066286024870,21125882087369230832268216⟩
theorem c355 : b355.Checked := ⟨valid52000_38096,Grid.audit355,drift99,tail52000,by decide +kernel⟩
def b356 : Book := ⟨Grid.plan356,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,12195609584901056331178015968822,54041066286024870,24178760030870122859064576⟩
theorem c356 : b356.Checked := ⟨valid52000_38096,Grid.audit356,drift100,tail52000,by decide +kernel⟩
def b357 : Book := ⟨Grid.plan357,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13648215476535075578092249401480,54041066286024870,26652971180465020274057088⟩
theorem c357 : b357.Checked := ⟨valid52000_38096,Grid.audit357,drift101,tail52000,by decide +kernel⟩
def b358 : Book := ⟨Grid.plan358,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13076501193376228795380734970342,54041066286024870,29740845926400640369005024⟩
theorem c358 : b358.Checked := ⟨valid52000_38096,Grid.audit358,drift102,tail52000,by decide +kernel⟩
def b359 : Book := ⟨Grid.plan359,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13061987155614586435117008692760,54041066286024870,31484540583743259629990592⟩
theorem c359 : b359.Checked := ⟨valid52000_38096,Grid.audit359,drift103,tail52000,by decide +kernel⟩
def b360 : Book := ⟨Grid.plan360,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13300564763359785256146936581724,54041066286024870,31195884237529872093115904⟩
theorem c360 : b360.Checked := ⟨valid52000_38096,Grid.audit360,drift104,tail52000,by decide +kernel⟩
def b361 : Book := ⟨Grid.plan361,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13490067339690966264519787072896,54041066286024870,33228025654440234092934368⟩
theorem c361 : b361.Checked := ⟨valid52000_38096,Grid.audit361,drift105,tail52000,by decide +kernel⟩
def b362 : Book := ⟨Grid.plan362,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13521861823759345828301921929458,54041066286024870,32279132064370367234106720⟩
theorem c362 : b362.Checked := ⟨valid52000_38096,Grid.audit362,drift106,tail52000,by decide +kernel⟩
def b363 : Book := ⟨Grid.plan363,x52000_38096,2845,1977094433,3001,6000,970,0,50,870,13542019803047598978014765512236,54041066286024870,32192720417752600780458496⟩
theorem c363 : b363.Checked := ⟨valid52000_38096,Grid.audit363,drift107,tail52000,by decide +kernel⟩
def b364 : Book := ⟨Grid.plan364,x52000_38096,2845,1977094433,3001,6000,970,0,50,1050,13564817530827727711233761922456,54041066286024870,30536653084854339848779008⟩
theorem c364 : b364.Checked := ⟨valid52000_38096,Grid.audit364,drift108,tail52000,by decide +kernel⟩
def b365 : Book := ⟨Grid.plan365,x52000_38096,2845,1977094433,3001,6000,970,0,50,1050,13804429256287730454606296192640,54041066286024870,33796613968874344097146656⟩
theorem c365 : b365.Checked := ⟨valid52000_38096,Grid.audit365,drift109,tail52000,by decide +kernel⟩
theorem col2_2 : Column 970 999 0 50 870 3001 6000 :=
  ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c336) (Row.extend 2 (Row.single c337) (Row.single c338))) (Row.extend 5 (Row.extend 4 (Row.single c339) (Row.single c340)) (Row.extend 6 (Row.single c341) (Row.single c342)))) (Row.extend 10 (Row.extend 8 (Row.single c343) (Row.extend 9 (Row.single c344) (Row.single c345))) (Row.extend 12 (Row.extend 11 (Row.single c346) (Row.single c347)) (Row.extend 14 (Row.single c348) (Row.single c349))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c350) (Row.extend 20 (Row.single c351) (Row.single c352))) (Row.extend 32 (Row.extend 28 (Row.single c353) (Row.single c354)) (Row.extend 40 (Row.single c355) (Row.single c356)))) (Row.extend 68 (Row.extend 56 (Row.single c357) (Row.extend 64 (Row.single c358) (Row.single c359))) (Row.extend 76 (Row.extend 72 (Row.single c360) (Row.single c361)) (Row.extend 78 (Row.single c362) (Row.single c363)))))),
   (Row.extend 90 (Row.single c364) (Row.single c365))⟩
def b464 : Book := ⟨Grid.plan464,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,41566048281004412302041467705448,54041066286024870,33522968421298974906153264⟩
theorem c464 : b464.Checked := ⟨valid52000_38097,Grid.audit464,drift80,tail52000,by decide +kernel⟩
def b465 : Book := ⟨Grid.plan465,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,39452867901138823064527943490384,54041066286024870,29948649552221412468226944⟩
theorem c465 : b465.Checked := ⟨valid52000_38097,Grid.audit465,drift81,tail52000,by decide +kernel⟩
def b466 : Book := ⟨Grid.plan466,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,37339809729648518845036946400552,54041066286024870,27686134620237851591785812⟩
theorem c466 : b466.Checked := ⟨valid52000_38097,Grid.audit466,drift82,tail52000,by decide +kernel⟩
def b467 : Book := ⟨Grid.plan467,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,36670643512150702561703933926800,54041066286024870,27282337294815172098991716⟩
theorem c467 : b467.Checked := ⟨valid52000_38097,Grid.audit467,drift83,tail52000,by decide +kernel⟩
def b468 : Book := ⟨Grid.plan468,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,36001477294652886278370921453048,54041066286024870,26975063799203106890165544⟩
theorem c468 : b468.Checked := ⟨valid52000_38097,Grid.audit468,drift84,tail52000,by decide +kernel⟩
def b469 : Book := ⟨Grid.plan469,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,35332433285530355013060436104528,54041066286024870,26570335484365379717999088⟩
theorem c469 : b469.Checked := ⟨valid52000_38097,Grid.audit469,drift85,tail52000,by decide +kernel⟩
def b470 : Book := ⟨Grid.plan470,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,34663267068032538729727423630776,54041066286024870,25137156044765725525192720⟩
theorem c470 : b470.Checked := ⟨valid52000_38097,Grid.audit470,drift86,tail52000,by decide +kernel⟩
def b471 : Book := ⟨Grid.plan471,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,34174602620830694065666975124688,54041066286024870,25998719879784586133365720⟩
theorem c471 : b471.Checked := ⟨valid52000_38097,Grid.audit471,drift87,tail52000,by decide +kernel⟩
def b472 : Book := ⟨Grid.plan472,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,33685938173628849401606526618600,54041066286024870,26876390431754728585711360⟩
theorem c472 : b472.Checked := ⟨valid52000_38097,Grid.audit472,drift88,tail52000,by decide +kernel⟩
def b473 : Book := ⟨Grid.plan473,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,33197273726427004737546078112512,54041066286024870,27774239369671865566419096⟩
theorem c473 : b473.Checked := ⟨valid52000_38097,Grid.audit473,drift89,tail52000,by decide +kernel⟩
def b474 : Book := ⟨Grid.plan474,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,32708609279225160073485629606424,54041066286024870,28688414107129281202594848⟩
theorem c474 : b474.Checked := ⟨valid52000_38097,Grid.audit474,drift90,tail52000,by decide +kernel⟩
def b475 : Book := ⟨Grid.plan475,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,30234547567142912615449504581264,54041066286024870,26262676307326100052057320⟩
theorem c475 : b475.Checked := ⟨valid52000_38097,Grid.audit475,drift91,tail52000,by decide +kernel⟩
def b476 : Book := ⟨Grid.plan476,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,27760485855060665157413379556104,54041066286024870,23267522231069238454979808⟩
theorem c476 : b476.Checked := ⟨valid52000_38097,Grid.audit476,drift92,tail52000,by decide +kernel⟩
def b477 : Book := ⟨Grid.plan477,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,22812362430896170241341129505784,54041066286024870,18418937333409263753861376⟩
theorem c477 : b477.Checked := ⟨valid52000_38097,Grid.audit477,drift93,tail52000,by decide +kernel⟩
def b478 : Book := ⟨Grid.plan478,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,20752145123091936215607375812856,54041066286024870,16741535019122858810530136⟩
theorem c478 : b478.Checked := ⟨valid52000_38097,Grid.audit478,drift94,tail52000,by decide +kernel⟩
def b479 : Book := ⟨Grid.plan479,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,18691805606912417171851094994696,54041066286024870,16858602552950297074257504⟩
theorem c479 : b479.Checked := ⟨valid52000_38097,Grid.audit479,drift95,tail52000,by decide +kernel⟩
def b480 : Book := ⟨Grid.plan480,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,16632909371665820486338680751380,54041066286024870,16715495449743323371824384⟩
theorem c480 : b480.Checked := ⟨valid52000_38097,Grid.audit480,drift96,tail52000,by decide +kernel⟩
def b481 : Book := ⟨Grid.plan481,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,15437419982968571683609063454604,54041066286024870,17217700962709521559790208⟩
theorem c481 : b481.Checked := ⟨valid52000_38097,Grid.audit481,drift97,tail52000,by decide +kernel⟩
def b482 : Book := ⟨Grid.plan482,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,14330172050479877482972951755696,54041066286024870,19820016498214042516555776⟩
theorem c482 : b482.Checked := ⟨valid52000_38097,Grid.audit482,drift98,tail52000,by decide +kernel⟩
def b483 : Book := ⟨Grid.plan483,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13495095572733750752189682032106,54041066286024870,21021224256620830048654344⟩
theorem c483 : b483.Checked := ⟨valid52000_38097,Grid.audit483,drift99,tail52000,by decide +kernel⟩
def b484 : Book := ⟨Grid.plan484,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,12195609584901056331178015968822,54041066286024870,22891850866576080806827312⟩
theorem c484 : b484.Checked := ⟨valid52000_38097,Grid.audit484,drift100,tail52000,by decide +kernel⟩
def b485 : Book := ⟨Grid.plan485,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13648215476535075578092249401480,54041066286024870,26469424041468469827883008⟩
theorem c485 : b485.Checked := ⟨valid52000_38097,Grid.audit485,drift101,tail52000,by decide +kernel⟩
def b486 : Book := ⟨Grid.plan486,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13076501193376228795380734970342,54041066286024870,29524836584768482655460672⟩
theorem c486 : b486.Checked := ⟨valid52000_38097,Grid.audit486,drift102,tail52000,by decide +kernel⟩
def b487 : Book := ⟨Grid.plan487,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13061987155614586435117008692760,54041066286024870,31234217157520761380496768⟩
theorem c487 : b487.Checked := ⟨valid52000_38097,Grid.audit487,drift103,tail52000,by decide +kernel⟩
def b488 : Book := ⟨Grid.plan488,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13300564763359785256146936581724,54041066286024870,32456451382430806802592000⟩
theorem c488 : b488.Checked := ⟨valid52000_38097,Grid.audit488,drift104,tail52000,by decide +kernel⟩
def b489 : Book := ⟨Grid.plan489,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13490067339690966264519787072896,54041066286024870,32950303725527423066188000⟩
theorem c489 : b489.Checked := ⟨valid52000_38097,Grid.audit489,drift105,tail52000,by decide +kernel⟩
def b490 : Book := ⟨Grid.plan490,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13521861823759345828301921929458,54041066286024870,32003875534785908540833200⟩
theorem c490 : b490.Checked := ⟨valid52000_38097,Grid.audit490,drift106,tail52000,by decide +kernel⟩
def b491 : Book := ⟨Grid.plan491,x52000_38097,2827,1977094433,3001,6000,1000,0,0,870,13542019803047598978014765512236,54041066286024870,31912621738617138986643456⟩
theorem c491 : b491.Checked := ⟨valid52000_38097,Grid.audit491,drift107,tail52000,by decide +kernel⟩
def b492 : Book := ⟨Grid.plan492,x52000_38097,2827,1977094433,3001,6000,1000,0,0,1050,13564817530827727711233761922456,54041066286024870,32845532347627227402508416⟩
theorem c492 : b492.Checked := ⟨valid52000_38097,Grid.audit492,drift108,tail52000,by decide +kernel⟩
def b493 : Book := ⟨Grid.plan493,x52000_38097,2827,1977094433,3001,6000,1000,0,0,1050,13804429256287730454606296192640,54041066286024870,33478707802704358448013840⟩
theorem c493 : b493.Checked := ⟨valid52000_38097,Grid.audit493,drift109,tail52000,by decide +kernel⟩
theorem col2_3 : Column 1000 1467 0 0 870 3001 6000 :=
  ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c464) (Row.extend 2 (Row.single c465) (Row.single c466))) (Row.extend 5 (Row.extend 4 (Row.single c467) (Row.single c468)) (Row.extend 6 (Row.single c469) (Row.single c470)))) (Row.extend 10 (Row.extend 8 (Row.single c471) (Row.extend 9 (Row.single c472) (Row.single c473))) (Row.extend 12 (Row.extend 11 (Row.single c474) (Row.single c475)) (Row.extend 14 (Row.single c476) (Row.single c477))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c478) (Row.extend 20 (Row.single c479) (Row.single c480))) (Row.extend 32 (Row.extend 28 (Row.single c481) (Row.single c482)) (Row.extend 40 (Row.single c483) (Row.single c484)))) (Row.extend 68 (Row.extend 56 (Row.single c485) (Row.extend 64 (Row.single c486) (Row.single c487))) (Row.extend 76 (Row.extend 72 (Row.single c488) (Row.single c489)) (Row.extend 78 (Row.single c490) (Row.single c491)))))),
   (Row.extend 90 (Row.single c492) (Row.single c493))⟩
def b592 : Book := ⟨Grid.plan592,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,41566048281004412302041467705448,54041066286024870,48981388250883519515086864⟩
theorem c592 : b592.Checked := ⟨valid52000_38107,Grid.audit592,drift80,tail52000,by decide +kernel⟩
def b593 : Book := ⟨Grid.plan593,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,39452867901138823064527943490384,54041066286024870,44564091060345305620468624⟩
theorem c593 : b593.Checked := ⟨valid52000_38107,Grid.audit593,drift81,tail52000,by decide +kernel⟩
def b594 : Book := ⟨Grid.plan594,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,37339809729648518845036946400552,54041066286024870,41815034681522722083461264⟩
theorem c594 : b594.Checked := ⟨valid52000_38107,Grid.audit594,drift82,tail52000,by decide +kernel⟩
def b595 : Book := ⟨Grid.plan595,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,36670643512150702561703933926800,54041066286024870,41684817663096503845267464⟩
theorem c595 : b595.Checked := ⟨valid52000_38107,Grid.audit595,drift83,tail52000,by decide +kernel⟩
def b596 : Book := ⟨Grid.plan596,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,36001477294652886278370921453048,54041066286024870,40105561736575438726019112⟩
theorem c596 : b596.Checked := ⟨valid52000_38107,Grid.audit596,drift84,tail52000,by decide +kernel⟩
def b597 : Book := ⟨Grid.plan597,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,35332433285530355013060436104528,54041066286024870,39979015559624206274088992⟩
theorem c597 : b597.Checked := ⟨valid52000_38107,Grid.audit597,drift85,tail52000,by decide +kernel⟩
def b598 : Book := ⟨Grid.plan598,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,34663267068032538729727423630776,54041066286024870,38430305099684390515610664⟩
theorem c598 : b598.Checked := ⟨valid52000_38107,Grid.audit598,drift86,tail52000,by decide +kernel⟩
def b599 : Book := ⟨Grid.plan599,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,34174602620830694065666975124688,54041066286024870,40028326764329868168246240⟩
theorem c599 : b599.Checked := ⟨valid52000_38107,Grid.audit599,drift87,tail52000,by decide +kernel⟩
def b600 : Book := ⟨Grid.plan600,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,33685938173628849401606526618600,54041066286024870,41665408128760034496871928⟩
theorem c600 : b600.Checked := ⟨valid52000_38107,Grid.audit600,drift88,tail52000,by decide +kernel⟩
def b601 : Book := ⟨Grid.plan601,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,33197273726427004737546078112512,54041066286024870,43327968281138411946625616⟩
theorem c601 : b601.Checked := ⟨valid52000_38107,Grid.audit601,drift89,tail52000,by decide +kernel⟩
def b602 : Book := ⟨Grid.plan602,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,32708609279225160073485629606424,54041066286024870,45035505894721502531971208⟩
theorem c602 : b602.Checked := ⟨valid52000_38107,Grid.audit602,drift90,tail52000,by decide +kernel⟩
def b603 : Book := ⟨Grid.plan603,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,30234547567142912615449504581264,54041066286024870,41900773034724643638229792⟩
theorem c603 : b603.Checked := ⟨valid52000_38107,Grid.audit603,drift91,tail52000,by decide +kernel⟩
def b604 : Book := ⟨Grid.plan604,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,27760485855060665157413379556104,54041066286024870,39463410165030253625138400⟩
theorem c604 : b604.Checked := ⟨valid52000_38107,Grid.audit604,drift92,tail52000,by decide +kernel⟩
def b605 : Book := ⟨Grid.plan605,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,22812362430896170241341129505784,54041066286024870,31593438226614991308910896⟩
theorem c605 : b605.Checked := ⟨valid52000_38107,Grid.audit605,drift93,tail52000,by decide +kernel⟩
def b606 : Book := ⟨Grid.plan606,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,20752145123091936215607375812856,54041066286024870,29581893796446905405121816⟩
theorem c606 : b606.Checked := ⟨valid52000_38107,Grid.audit606,drift94,tail52000,by decide +kernel⟩
def b607 : Book := ⟨Grid.plan607,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,18691805606912417171851094994696,54041066286024870,28848833084368250944949120⟩
theorem c607 : b607.Checked := ⟨valid52000_38107,Grid.audit607,drift95,tail52000,by decide +kernel⟩
def b608 : Book := ⟨Grid.plan608,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,16632909371665820486338680751380,54041066286024870,29818508263458828549818544⟩
theorem c608 : b608.Checked := ⟨valid52000_38107,Grid.audit608,drift96,tail52000,by decide +kernel⟩
def b609 : Book := ⟨Grid.plan609,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,15437419982968571683609063454604,54041066286024870,28734230258585697376445440⟩
theorem c609 : b609.Checked := ⟨valid52000_38107,Grid.audit609,drift97,tail52000,by decide +kernel⟩
def b610 : Book := ⟨Grid.plan610,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,14330172050479877482972951755696,54041066286024870,29867795647768208256753440⟩
theorem c610 : b610.Checked := ⟨valid52000_38107,Grid.audit610,drift98,tail52000,by decide +kernel⟩
def b611 : Book := ⟨Grid.plan611,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13495095572733750752189682032106,54041066286024870,35826469907105231702634888⟩
theorem c611 : b611.Checked := ⟨valid52000_38107,Grid.audit611,drift99,tail52000,by decide +kernel⟩
def b612 : Book := ⟨Grid.plan612,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,12195609584901056331178015968822,54041066286024870,38116641848833890955274376⟩
theorem c612 : b612.Checked := ⟨valid52000_38107,Grid.audit612,drift100,tail52000,by decide +kernel⟩
def b613 : Book := ⟨Grid.plan613,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13648215476535075578092249401480,54041066286024870,42279589793987128612783296⟩
theorem c613 : b613.Checked := ⟨valid52000_38107,Grid.audit613,drift101,tail52000,by decide +kernel⟩
def b614 : Book := ⟨Grid.plan614,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13076501193376228795380734970342,54041066286024870,48516524215367802675704232⟩
theorem c614 : b614.Checked := ⟨valid52000_38107,Grid.audit614,drift102,tail52000,by decide +kernel⟩
def b615 : Book := ⟨Grid.plan615,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13061987155614586435117008692760,54041066286024870,48603079974428743687929216⟩
theorem c615 : b615.Checked := ⟨valid52000_38107,Grid.audit615,drift103,tail52000,by decide +kernel⟩
def b616 : Book := ⟨Grid.plan616,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13300564763359785256146936581724,54041066286024870,50530573549251360381575616⟩
theorem c616 : b616.Checked := ⟨valid52000_38107,Grid.audit616,drift104,tail52000,by decide +kernel⟩
def b617 : Book := ⟨Grid.plan617,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13490067339690966264519787072896,54041066286024870,53623519604720277587180160⟩
theorem c617 : b617.Checked := ⟨valid52000_38107,Grid.audit617,drift105,tail52000,by decide +kernel⟩
def b618 : Book := ⟨Grid.plan618,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13521861823759345828301921929458,54041066286024870,52193127297575761977647232⟩
theorem c618 : b618.Checked := ⟨valid52000_38107,Grid.audit618,drift106,tail52000,by decide +kernel⟩
def b619 : Book := ⟨Grid.plan619,x52000_38107,2545,1977094433,3001,6000,1468,0,0,870,13542019803047598978014765512236,54041066286024870,52158893771185039348161408⟩
theorem c619 : b619.Checked := ⟨valid52000_38107,Grid.audit619,drift107,tail52000,by decide +kernel⟩
def b620 : Book := ⟨Grid.plan620,x52000_38107,2545,1977094433,3001,6000,1468,0,0,1050,13564817530827727711233761922456,54041066286024870,48039194319312269430950784⟩
theorem c620 : b620.Checked := ⟨valid52000_38107,Grid.audit620,drift108,tail52000,by decide +kernel⟩
def b621 : Book := ⟨Grid.plan621,x52000_38107,2545,1977094433,3001,6000,1468,0,0,1050,13804429256287730454606296192640,54041066286024870,52859066888140846759528392⟩
theorem c621 : b621.Checked := ⟨valid52000_38107,Grid.audit621,drift109,tail52000,by decide +kernel⟩
theorem col2_4 : Column 1468 5460 0 0 870 3001 6000 :=
  ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c592) (Row.extend 2 (Row.single c593) (Row.single c594))) (Row.extend 5 (Row.extend 4 (Row.single c595) (Row.single c596)) (Row.extend 6 (Row.single c597) (Row.single c598)))) (Row.extend 10 (Row.extend 8 (Row.single c599) (Row.extend 9 (Row.single c600) (Row.single c601))) (Row.extend 12 (Row.extend 11 (Row.single c602) (Row.single c603)) (Row.extend 14 (Row.single c604) (Row.single c605))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c606) (Row.extend 20 (Row.single c607) (Row.single c608))) (Row.extend 32 (Row.extend 28 (Row.single c609) (Row.single c610)) (Row.extend 40 (Row.single c611) (Row.single c612)))) (Row.extend 68 (Row.extend 56 (Row.single c613) (Row.extend 64 (Row.single c614) (Row.single c615))) (Row.extend 76 (Row.extend 72 (Row.single c616) (Row.single c617)) (Row.extend 78 (Row.single c618) (Row.single c619)))))),
   (Row.extend 90 (Row.single c620) (Row.single c621))⟩
end Iris71.Geo.Radial.Quintic.Catalog
end AgMerge_QuinticBooks2

section AgMerge_QuinticBooks3
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Quintic.Catalog
open Atlas71.Physical.Mixed.Numeric
theorem tail37000 : depthTail 37000 12145 = 13854749722921008 := by decide +kernel
theorem drift110 : drift 37000 12145 1930319433 243805 5 6001 1 7401 = 7389787124146433594344138677492 := by decide +kernel
theorem drift111 : drift 37000 12145 1930319433 222788 5 6001 3 7401 = 6638577374914308468231266411532 := by decide +kernel
theorem drift112 : drift 37000 12145 1930319433 218584 5 6001 5 7401 = 6400747905042869455495685812308 := by decide +kernel
theorem drift113 : drift 37000 12145 1930319433 214381 5 6001 7 7401 = 6162948969893333772690122300556 := by decide +kernel
theorem drift114 : drift 37000 12145 1930319433 212279 5 6001 9 7401 = 5989303485462694272850459567476 := by decide +kernel
theorem drift115 : drift 37000 12145 1930319433 210177 5 6001 11 7401 = 5815658001032054773010796834396 := by decide +kernel
theorem drift116 : drift 37000 12145 1930319433 184956 5 6001 13 7401 = 4936080280918330621106088836148 := by decide +kernel
theorem drift117 : drift 37000 12145 1930319433 151328 5 6001 17 7401 = 3690335654773471760603981593860 := by decide +kernel
theorem drift118 : drift 37000 12145 1930319433 134513 5 6001 21 6406 = 2958205148971927576367551669968 := by decide +kernel
theorem drift119 : drift 37000 12145 1930319433 134513 5 6001 25 5381 = 2745862321665395778283706729616 := by decide +kernel
theorem drift120 : drift 37000 12145 1930319433 135564 5 6001 33 4108 = 2400793767958990924476781166628 := by decide +kernel
theorem drift121 : drift 37000 12145 1930319433 138367 5 6001 41 3375 = 2169900965458036339214218009470 := by decide +kernel
theorem drift122 : drift 37000 12145 1930319433 158946 5 6001 49 3244 = 2428388620326723493292158202796 := by decide +kernel
theorem drift123 : drift 37000 12145 1930319433 164779 5 6001 57 2891 = 2326826176518722259877950474864 := by decide +kernel
theorem drift124 : drift 37000 12145 1930319433 173922 5 6001 65 2676 = 2324346086704611361961478759768 := by decide +kernel
theorem drift125 : drift 37000 12145 1930319433 186087 5 6001 73 2550 = 2400557773253023379848157142408 := by decide +kernel
theorem drift126 : drift 37000 12145 1930319433 195141 5 6001 81 2410 = 2413915855509759785029820548548 := by decide +kernel
theorem drift127 : drift 37000 12145 1930319433 207235 5 6001 91 2278 = 2456631235615566632036168659968 := by decide +kernel
def b110 : Book := ⟨Grid.plan110,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,7389787124146433594344138677492,13854749722921008,4895817780353849868445994⟩
theorem c110 : b110.Checked := ⟨valid37000_27107,Grid.audit110,drift110,tail37000,by decide +kernel⟩
def b111 : Book := ⟨Grid.plan111,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,6638577374914308468231266411532,13854749722921008,4058362176082963024583460⟩
theorem c111 : b111.Checked := ⟨valid37000_27107,Grid.audit111,drift111,tail37000,by decide +kernel⟩
def b112 : Book := ⟨Grid.plan112,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,6400747905042869455495685812308,13854749722921008,3811142297119308674769320⟩
theorem c112 : b112.Checked := ⟨valid37000_27107,Grid.audit112,drift112,tail37000,by decide +kernel⟩
def b113 : Book := ⟨Grid.plan113,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,6162948969893333772690122300556,13854749722921008,3590189049861823105142108⟩
theorem c113 : b113.Checked := ⟨valid37000_27107,Grid.audit113,drift113,tail37000,by decide +kernel⟩
def b114 : Book := ⟨Grid.plan114,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,5989303485462694272850459567476,13854749722921008,3850993539781687292913322⟩
theorem c114 : b114.Checked := ⟨valid37000_27107,Grid.audit114,drift114,tail37000,by decide +kernel⟩
def b115 : Book := ⟨Grid.plan115,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,5815658001032054773010796834396,13854749722921008,4240523357096181289209306⟩
theorem c115 : b115.Checked := ⟨valid37000_27107,Grid.audit115,drift115,tail37000,by decide +kernel⟩
def b116 : Book := ⟨Grid.plan116,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,4936080280918330621106088836148,13854749722921008,3447789284518695757656678⟩
theorem c116 : b116.Checked := ⟨valid37000_27107,Grid.audit116,drift116,tail37000,by decide +kernel⟩
def b117 : Book := ⟨Grid.plan117,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,3690335654773471760603981593860,13854749722921008,2426224125457345281020966⟩
theorem c117 : b117.Checked := ⟨valid37000_27107,Grid.audit117,drift117,tail37000,by decide +kernel⟩
def b118 : Book := ⟨Grid.plan118,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2958205148971927576367551669968,13854749722921008,2434956287033282320161760⟩
theorem c118 : b118.Checked := ⟨valid37000_27107,Grid.audit118,drift118,tail37000,by decide +kernel⟩
def b119 : Book := ⟨Grid.plan119,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2745862321665395778283706729616,13854749722921008,2637507610797528088159344⟩
theorem c119 : b119.Checked := ⟨valid37000_27107,Grid.audit119,drift119,tail37000,by decide +kernel⟩
def b120 : Book := ⟨Grid.plan120,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2400793767958990924476781166628,13854749722921008,3171367149923737384976384⟩
theorem c120 : b120.Checked := ⟨valid37000_27107,Grid.audit120,drift120,tail37000,by decide +kernel⟩
def b121 : Book := ⟨Grid.plan121,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2169900965458036339214218009470,13854749722921008,3470289543225686867591600⟩
theorem c121 : b121.Checked := ⟨valid37000_27107,Grid.audit121,drift121,tail37000,by decide +kernel⟩
def b122 : Book := ⟨Grid.plan122,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2428388620326723493292158202796,13854749722921008,4139479250731845691854592⟩
theorem c122 : b122.Checked := ⟨valid37000_27107,Grid.audit122,drift122,tail37000,by decide +kernel⟩
def b123 : Book := ⟨Grid.plan123,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2326826176518722259877950474864,13854749722921008,4423203438764627821103600⟩
theorem c123 : b123.Checked := ⟨valid37000_27107,Grid.audit123,drift123,tail37000,by decide +kernel⟩
def b124 : Book := ⟨Grid.plan124,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2324346086704611361961478759768,13854749722921008,4960470438767331478743552⟩
theorem c124 : b124.Checked := ⟨valid37000_27107,Grid.audit124,drift124,tail37000,by decide +kernel⟩
def b125 : Book := ⟨Grid.plan125,x37000_27107,2025,1930319433,6001,11000,970,908,0,970,2400557773253023379848157142408,13854749722921008,5144146939342417655889824⟩
theorem c125 : b125.Checked := ⟨valid37000_27107,Grid.audit125,drift125,tail37000,by decide +kernel⟩
def b126 : Book := ⟨Grid.plan126,x37000_27107,2025,1930319433,6001,11000,970,908,0,1050,2413915855509759785029820548548,13854749722921008,5057123714447800708262400⟩
theorem c126 : b126.Checked := ⟨valid37000_27107,Grid.audit126,drift126,tail37000,by decide +kernel⟩
def b127 : Book := ⟨Grid.plan127,x37000_27107,2025,1930319433,6001,11000,970,908,0,1050,2456631235615566632036168659968,13854749722921008,5242598506894525340231936⟩
theorem c127 : b127.Checked := ⟨valid37000_27107,Grid.audit127,drift127,tail37000,by decide +kernel⟩
theorem col3_0 : Column 970 999 908 0 970 6001 11000 :=
  ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c110) (Row.single c111)) (Row.extend 6 (Row.single c112) (Row.single c113))) (Row.extend 12 (Row.extend 10 (Row.single c114) (Row.single c115)) (Row.extend 16 (Row.single c116) (Row.single c117)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single c118) (Row.single c119)) (Row.extend 40 (Row.single c120) (Row.single c121))) (Row.extend 64 (Row.extend 56 (Row.single c122) (Row.single c123)) (Row.extend 72 (Row.single c124) (Row.single c125))))),
   (Row.extend 90 (Row.single c126) (Row.single c127))⟩
def b238 : Book := ⟨Grid.plan238,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,7389787124146433594344138677492,13854749722921008,5565810583998694507621920⟩
theorem c238 : b238.Checked := ⟨valid37000_27107,Grid.audit238,drift110,tail37000,by decide +kernel⟩
def b239 : Book := ⟨Grid.plan239,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,6638577374914308468231266411532,13854749722921008,4703921408573602301230980⟩
theorem c239 : b239.Checked := ⟨valid37000_27107,Grid.audit239,drift111,tail37000,by decide +kernel⟩
def b240 : Book := ⟨Grid.plan240,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,6400747905042869455495685812308,13854749722921008,4386371638401245709797244⟩
theorem c240 : b240.Checked := ⟨valid37000_27107,Grid.audit240,drift112,tail37000,by decide +kernel⟩
def b241 : Book := ⟨Grid.plan241,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,6162948969893333772690122300556,13854749722921008,4087328323756201862659688⟩
theorem c241 : b241.Checked := ⟨valid37000_27107,Grid.audit241,drift113,tail37000,by decide +kernel⟩
def b242 : Book := ⟨Grid.plan242,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,5989303485462694272850459567476,13854749722921008,4380982302930189343716448⟩
theorem c242 : b242.Checked := ⟨valid37000_27107,Grid.audit242,drift114,tail37000,by decide +kernel⟩
def b243 : Book := ⟨Grid.plan243,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,5815658001032054773010796834396,13854749722921008,4686270745101739804461640⟩
theorem c243 : b243.Checked := ⟨valid37000_27107,Grid.audit243,drift115,tail37000,by decide +kernel⟩
def b244 : Book := ⟨Grid.plan244,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,4936080280918330621106088836148,13854749722921008,3994065354331254719276292⟩
theorem c244 : b244.Checked := ⟨valid37000_27107,Grid.audit244,drift116,tail37000,by decide +kernel⟩
def b245 : Book := ⟨Grid.plan245,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,3690335654773471760603981593860,13854749722921008,2837803990159065546005296⟩
theorem c245 : b245.Checked := ⟨valid37000_27107,Grid.audit245,drift117,tail37000,by decide +kernel⟩
def b246 : Book := ⟨Grid.plan246,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2958205148971927576367551669968,13854749722921008,2643155282293049141943824⟩
theorem c246 : b246.Checked := ⟨valid37000_27107,Grid.audit246,drift118,tail37000,by decide +kernel⟩
def b247 : Book := ⟨Grid.plan247,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2745862321665395778283706729616,13854749722921008,3070449652754489345585312⟩
theorem c247 : b247.Checked := ⟨valid37000_27107,Grid.audit247,drift119,tail37000,by decide +kernel⟩
def b248 : Book := ⟨Grid.plan248,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2400793767958990924476781166628,13854749722921008,3608873706933619829069824⟩
theorem c248 : b248.Checked := ⟨valid37000_27107,Grid.audit248,drift120,tail37000,by decide +kernel⟩
def b249 : Book := ⟨Grid.plan249,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2169900965458036339214218009470,13854749722921008,3932629174087668724986560⟩
theorem c249 : b249.Checked := ⟨valid37000_27107,Grid.audit249,drift121,tail37000,by decide +kernel⟩
def b250 : Book := ⟨Grid.plan250,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2428388620326723493292158202796,13854749722921008,4433209231931190339997760⟩
theorem c250 : b250.Checked := ⟨valid37000_27107,Grid.audit250,drift122,tail37000,by decide +kernel⟩
def b251 : Book := ⟨Grid.plan251,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2326826176518722259877950474864,13854749722921008,4970986664381512418388800⟩
theorem c251 : b251.Checked := ⟨valid37000_27107,Grid.audit251,drift123,tail37000,by decide +kernel⟩
def b252 : Book := ⟨Grid.plan252,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2324346086704611361961478759768,13854749722921008,5546583301232167386725376⟩
theorem c252 : b252.Checked := ⟨valid37000_27107,Grid.audit252,drift124,tail37000,by decide +kernel⟩
def b253 : Book := ⟨Grid.plan253,x37000_27107,2025,1930319433,6001,11000,970,820,21,960,2400557773253023379848157142408,13854749722921008,5696277760399175512537600⟩
theorem c253 : b253.Checked := ⟨valid37000_27107,Grid.audit253,drift125,tail37000,by decide +kernel⟩
def b254 : Book := ⟨Grid.plan254,x37000_27107,2025,1930319433,6001,11000,970,820,21,1050,2413915855509759785029820548548,13854749722921008,5565497572879116970148864⟩
theorem c254 : b254.Checked := ⟨valid37000_27107,Grid.audit254,drift126,tail37000,by decide +kernel⟩
def b255 : Book := ⟨Grid.plan255,x37000_27107,2025,1930319433,6001,11000,970,820,21,1050,2456631235615566632036168659968,13854749722921008,5792273351523888021520080⟩
theorem c255 : b255.Checked := ⟨valid37000_27107,Grid.audit255,drift127,tail37000,by decide +kernel⟩
theorem col3_1 : Column 970 999 820 21 960 6001 11000 :=
  ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c238) (Row.single c239)) (Row.extend 6 (Row.single c240) (Row.single c241))) (Row.extend 12 (Row.extend 10 (Row.single c242) (Row.single c243)) (Row.extend 16 (Row.single c244) (Row.single c245)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single c246) (Row.single c247)) (Row.extend 40 (Row.single c248) (Row.single c249))) (Row.extend 64 (Row.extend 56 (Row.single c250) (Row.single c251)) (Row.extend 72 (Row.single c252) (Row.single c253))))),
   (Row.extend 90 (Row.single c254) (Row.single c255))⟩
def b366 : Book := ⟨Grid.plan366,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,7389787124146433594344138677492,13854749722921008,6196448762299000860039316⟩
theorem c366 : b366.Checked := ⟨valid37000_27107,Grid.audit366,drift110,tail37000,by decide +kernel⟩
def b367 : Book := ⟨Grid.plan367,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,6638577374914308468231266411532,13854749722921008,5160415458244328118866452⟩
theorem c367 : b367.Checked := ⟨valid37000_27107,Grid.audit367,drift111,tail37000,by decide +kernel⟩
def b368 : Book := ⟨Grid.plan368,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,6400747905042869455495685812308,13854749722921008,4845813885322066663539948⟩
theorem c368 : b368.Checked := ⟨valid37000_27107,Grid.audit368,drift112,tail37000,by decide +kernel⟩
def b369 : Book := ⟨Grid.plan369,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,6162948969893333772690122300556,13854749722921008,4548124467622183672118552⟩
theorem c369 : b369.Checked := ⟨valid37000_27107,Grid.audit369,drift113,tail37000,by decide +kernel⟩
def b370 : Book := ⟨Grid.plan370,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,5989303485462694272850459567476,13854749722921008,4892877807180846616544336⟩
theorem c370 : b370.Checked := ⟨valid37000_27107,Grid.audit370,drift114,tail37000,by decide +kernel⟩
def b371 : Book := ⟨Grid.plan371,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,5815658001032054773010796834396,13854749722921008,5250785707935720864715904⟩
theorem c371 : b371.Checked := ⟨valid37000_27107,Grid.audit371,drift115,tail37000,by decide +kernel⟩
def b372 : Book := ⟨Grid.plan372,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,4936080280918330621106088836148,13854749722921008,4329067757931257237154704⟩
theorem c372 : b372.Checked := ⟨valid37000_27107,Grid.audit372,drift116,tail37000,by decide +kernel⟩
def b373 : Book := ⟨Grid.plan373,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,3690335654773471760603981593860,13854749722921008,3286398678254826219245856⟩
theorem c373 : b373.Checked := ⟨valid37000_27107,Grid.audit373,drift117,tail37000,by decide +kernel⟩
def b374 : Book := ⟨Grid.plan374,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2958205148971927576367551669968,13854749722921008,2903301512340049455991488⟩
theorem c374 : b374.Checked := ⟨valid37000_27107,Grid.audit374,drift118,tail37000,by decide +kernel⟩
def b375 : Book := ⟨Grid.plan375,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2745862321665395778283706729616,13854749722921008,3252691402362866217939216⟩
theorem c375 : b375.Checked := ⟨valid37000_27107,Grid.audit375,drift119,tail37000,by decide +kernel⟩
def b376 : Book := ⟨Grid.plan376,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2400793767958990924476781166628,13854749722921008,3812160159582139110301440⟩
theorem c376 : b376.Checked := ⟨valid37000_27107,Grid.audit376,drift120,tail37000,by decide +kernel⟩
def b377 : Book := ⟨Grid.plan377,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2169900965458036339214218009470,13854749722921008,3952385593646669945577280⟩
theorem c377 : b377.Checked := ⟨valid37000_27107,Grid.audit377,drift121,tail37000,by decide +kernel⟩
def b378 : Book := ⟨Grid.plan378,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2428388620326723493292158202796,13854749722921008,4457976188850755246632960⟩
theorem c378 : b378.Checked := ⟨valid37000_27107,Grid.audit378,drift122,tail37000,by decide +kernel⟩
def b379 : Book := ⟨Grid.plan379,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2326826176518722259877950474864,13854749722921008,5001754270107895735945920⟩
theorem c379 : b379.Checked := ⟨valid37000_27107,Grid.audit379,drift123,tail37000,by decide +kernel⟩
def b380 : Book := ⟨Grid.plan380,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2324346086704611361961478759768,13854749722921008,5582013874414360738440192⟩
theorem c380 : b380.Checked := ⟨valid37000_27107,Grid.audit380,drift124,tail37000,by decide +kernel⟩
def b381 : Book := ⟨Grid.plan381,x37000_27107,2025,1930319433,6001,11000,970,0,50,960,2400557773253023379848157142408,13854749722921008,5734025581008547038428800⟩
theorem c381 : b381.Checked := ⟨valid37000_27107,Grid.audit381,drift125,tail37000,by decide +kernel⟩
def b382 : Book := ⟨Grid.plan382,x37000_27107,2025,1930319433,6001,11000,970,0,50,1050,2413915855509759785029820548548,13854749722921008,5828583781025510915101536⟩
theorem c382 : b382.Checked := ⟨valid37000_27107,Grid.audit382,drift126,tail37000,by decide +kernel⟩
def b383 : Book := ⟨Grid.plan383,x37000_27107,2025,1930319433,6001,11000,970,0,50,1050,2456631235615566632036168659968,13854749722921008,5834935554379273596255200⟩
theorem c383 : b383.Checked := ⟨valid37000_27107,Grid.audit383,drift127,tail37000,by decide +kernel⟩
theorem col3_2 : Column 970 999 0 50 960 6001 11000 :=
  ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c366) (Row.single c367)) (Row.extend 6 (Row.single c368) (Row.single c369))) (Row.extend 12 (Row.extend 10 (Row.single c370) (Row.single c371)) (Row.extend 16 (Row.single c372) (Row.single c373)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single c374) (Row.single c375)) (Row.extend 40 (Row.single c376) (Row.single c377))) (Row.extend 64 (Row.extend 56 (Row.single c378) (Row.single c379)) (Row.extend 72 (Row.single c380) (Row.single c381))))),
   (Row.extend 90 (Row.single c382) (Row.single c383))⟩
def b494 : Book := ⟨Grid.plan494,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,7389787124146433594344138677492,13854749722921008,5873008237669309248543296⟩
theorem c494 : b494.Checked := ⟨valid37000_27107,Grid.audit494,drift110,tail37000,by decide +kernel⟩
def b495 : Book := ⟨Grid.plan495,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,6638577374914308468231266411532,13854749722921008,4869046671800658964725800⟩
theorem c495 : b495.Checked := ⟨valid37000_27107,Grid.audit495,drift111,tail37000,by decide +kernel⟩
def b496 : Book := ⟨Grid.plan496,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,6400747905042869455495685812308,13854749722921008,4552114891783768890808720⟩
theorem c496 : b496.Checked := ⟨valid37000_27107,Grid.audit496,drift112,tail37000,by decide +kernel⟩
def b497 : Book := ⟨Grid.plan497,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,6162948969893333772690122300556,13854749722921008,4252689824953823835240792⟩
theorem c497 : b497.Checked := ⟨valid37000_27107,Grid.audit497,drift113,tail37000,by decide +kernel⟩
def b498 : Book := ⟨Grid.plan498,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,5989303485462694272850459567476,13854749722921008,4564300068599120360181664⟩
theorem c498 : b498.Checked := ⟨valid37000_27107,Grid.audit498,drift114,tail37000,by decide +kernel⟩
def b499 : Book := ⟨Grid.plan499,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,5815658001032054773010796834396,13854749722921008,4887781212502030432455016⟩
theorem c499 : b499.Checked := ⟨valid37000_27107,Grid.audit499,drift115,tail37000,by decide +kernel⟩
def b500 : Book := ⟨Grid.plan500,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,4936080280918330621106088836148,13854749722921008,4121377686578597940639172⟩
theorem c500 : b500.Checked := ⟨valid37000_27107,Grid.audit500,drift116,tail37000,by decide +kernel⟩
def b501 : Book := ⟨Grid.plan501,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,3690335654773471760603981593860,13854749722921008,2996337256751104582601876⟩
theorem c501 : b501.Checked := ⟨valid37000_27107,Grid.audit501,drift117,tail37000,by decide +kernel⟩
def b502 : Book := ⟨Grid.plan502,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2958205148971927576367551669968,13854749722921008,2893799323590036732287640⟩
theorem c502 : b502.Checked := ⟨valid37000_27107,Grid.audit502,drift118,tail37000,by decide +kernel⟩
def b503 : Book := ⟨Grid.plan503,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2745862321665395778283706729616,13854749722921008,3240102278845211366962816⟩
theorem c503 : b503.Checked := ⟨valid37000_27107,Grid.audit503,drift119,tail37000,by decide +kernel⟩
def b504 : Book := ⟨Grid.plan504,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2400793767958990924476781166628,13854749722921008,3792021860558338203353600⟩
theorem c504 : b504.Checked := ⟨valid37000_27107,Grid.audit504,drift120,tail37000,by decide +kernel⟩
def b505 : Book := ⟨Grid.plan505,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2169900965458036339214218009470,13854749722921008,3928220252070749070027200⟩
theorem c505 : b505.Checked := ⟨valid37000_27107,Grid.audit505,drift121,tail37000,by decide +kernel⟩
def b506 : Book := ⟨Grid.plan506,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2428388620326723493292158202796,13854749722921008,4427361997876026219640320⟩
theorem c506 : b506.Checked := ⟨valid37000_27107,Grid.audit506,drift122,tail37000,by decide +kernel⟩
def b507 : Book := ⟨Grid.plan507,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2326826176518722259877950474864,13854749722921008,4964038278556681835527200⟩
theorem c507 : b507.Checked := ⟨valid37000_27107,Grid.audit507,drift123,tail37000,by decide +kernel⟩
def b508 : Book := ⟨Grid.plan508,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2324346086704611361961478759768,13854749722921008,5740470856113325495426848⟩
theorem c508 : b508.Checked := ⟨valid37000_27107,Grid.audit508,drift124,tail37000,by decide +kernel⟩
def b509 : Book := ⟨Grid.plan509,x37000_27107,2013,1930319433,6001,11000,1000,0,0,960,2400557773253023379848157142408,13854749722921008,5924062473313228993814528⟩
theorem c509 : b509.Checked := ⟨valid37000_27107,Grid.audit509,drift125,tail37000,by decide +kernel⟩
def b510 : Book := ⟨Grid.plan510,x37000_27107,2013,1930319433,6001,11000,1000,0,0,1050,2413915855509759785029820548548,13854749722921008,5836843144505769619106080⟩
theorem c510 : b510.Checked := ⟨valid37000_27107,Grid.audit510,drift126,tail37000,by decide +kernel⟩
def b511 : Book := ⟨Grid.plan511,x37000_27107,2013,1930319433,6001,11000,1000,0,0,1050,2456631235615566632036168659968,13854749722921008,5782052819984217521395920⟩
theorem c511 : b511.Checked := ⟨valid37000_27107,Grid.audit511,drift127,tail37000,by decide +kernel⟩
theorem col3_3 : Column 1000 1467 0 0 960 6001 11000 :=
  ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c494) (Row.single c495)) (Row.extend 6 (Row.single c496) (Row.single c497))) (Row.extend 12 (Row.extend 10 (Row.single c498) (Row.single c499)) (Row.extend 16 (Row.single c500) (Row.single c501)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single c502) (Row.single c503)) (Row.extend 40 (Row.single c504) (Row.single c505))) (Row.extend 64 (Row.extend 56 (Row.single c506) (Row.single c507)) (Row.extend 72 (Row.single c508) (Row.single c509))))),
   (Row.extend 90 (Row.single c510) (Row.single c511))⟩
def b622 : Book := ⟨Grid.plan622,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,7389787124146433594344138677492,13854749722921008,8924967211736534062099104⟩
theorem c622 : b622.Checked := ⟨valid37000_27115,Grid.audit622,drift110,tail37000,by decide +kernel⟩
def b623 : Book := ⟨Grid.plan623,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,6638577374914308468231266411532,13854749722921008,7662800332147119196237616⟩
theorem c623 : b623.Checked := ⟨valid37000_27115,Grid.audit623,drift111,tail37000,by decide +kernel⟩
def b624 : Book := ⟨Grid.plan624,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,6400747905042869455495685812308,13854749722921008,7369168433956655098797112⟩
theorem c624 : b624.Checked := ⟨valid37000_27115,Grid.audit624,drift112,tail37000,by decide +kernel⟩
def b625 : Book := ⟨Grid.plan625,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,6162948969893333772690122300556,13854749722921008,7082451215622401008281232⟩
theorem c625 : b625.Checked := ⟨valid37000_27115,Grid.audit625,drift113,tail37000,by decide +kernel⟩
def b626 : Book := ⟨Grid.plan626,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,5989303485462694272850459567476,13854749722921008,7654408743894711066358984⟩
theorem c626 : b626.Checked := ⟨valid37000_27115,Grid.audit626,drift114,tail37000,by decide +kernel⟩
def b627 : Book := ⟨Grid.plan627,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,5815658001032054773010796834396,13854749722921008,8257252887861648939456432⟩
theorem c627 : b627.Checked := ⟨valid37000_27115,Grid.audit627,drift115,tail37000,by decide +kernel⟩
def b628 : Book := ⟨Grid.plan628,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,4936080280918330621106088836148,13854749722921008,7626906172065516510670104⟩
theorem c628 : b628.Checked := ⟨valid37000_27115,Grid.audit628,drift116,tail37000,by decide +kernel⟩
def b629 : Book := ⟨Grid.plan629,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,3690335654773471760603981593860,13854749722921008,5719408855516773151552264⟩
theorem c629 : b629.Checked := ⟨valid37000_27115,Grid.audit629,drift117,tail37000,by decide +kernel⟩
def b630 : Book := ⟨Grid.plan630,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2958205148971927576367551669968,13854749722921008,5083234341191228473888208⟩
theorem c630 : b630.Checked := ⟨valid37000_27115,Grid.audit630,drift118,tail37000,by decide +kernel⟩
def b631 : Book := ⟨Grid.plan631,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2745862321665395778283706729616,13854749722921008,6071751654302424157719864⟩
theorem c631 : b631.Checked := ⟨valid37000_27115,Grid.audit631,drift119,tail37000,by decide +kernel⟩
def b632 : Book := ⟨Grid.plan632,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2400793767958990924476781166628,13854749722921008,6159091017172320535160640⟩
theorem c632 : b632.Checked := ⟨valid37000_27115,Grid.audit632,drift120,tail37000,by decide +kernel⟩
def b633 : Book := ⟨Grid.plan633,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2169900965458036339214218009470,13854749722921008,6278176540937261053686600⟩
theorem c633 : b633.Checked := ⟨valid37000_27115,Grid.audit633,drift121,tail37000,by decide +kernel⟩
def b634 : Book := ⟨Grid.plan634,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2428388620326723493292158202796,13854749722921008,7106418961081900381067552⟩
theorem c634 : b634.Checked := ⟨valid37000_27115,Grid.audit634,drift122,tail37000,by decide +kernel⟩
def b635 : Book := ⟨Grid.plan635,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2326826176518722259877950474864,13854749722921008,7853628395374640161418040⟩
theorem c635 : b635.Checked := ⟨valid37000_27115,Grid.audit635,drift123,tail37000,by decide +kernel⟩
def b636 : Book := ⟨Grid.plan636,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2324346086704611361961478759768,13854749722921008,9061875391171551517011712⟩
theorem c636 : b636.Checked := ⟨valid37000_27115,Grid.audit636,drift124,tail37000,by decide +kernel⟩
def b637 : Book := ⟨Grid.plan637,x37000_27115,1811,1930319433,6001,11000,1468,0,0,960,2400557773253023379848157142408,13854749722921008,9696531579703893046798320⟩
theorem c637 : b637.Checked := ⟨valid37000_27115,Grid.audit637,drift125,tail37000,by decide +kernel⟩
def b638 : Book := ⟨Grid.plan638,x37000_27115,1811,1930319433,6001,11000,1468,0,0,1050,2413915855509759785029820548548,13854749722921008,9203836130151061885335360⟩
theorem c638 : b638.Checked := ⟨valid37000_27115,Grid.audit638,drift126,tail37000,by decide +kernel⟩
def b639 : Book := ⟨Grid.plan639,x37000_27115,1811,1930319433,6001,11000,1468,0,0,1050,2456631235615566632036168659968,13854749722921008,9943764299037412372395360⟩
theorem c639 : b639.Checked := ⟨valid37000_27115,Grid.audit639,drift127,tail37000,by decide +kernel⟩
theorem col3_4 : Column 1468 5460 0 0 960 6001 11000 :=
  ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c622) (Row.single c623)) (Row.extend 6 (Row.single c624) (Row.single c625))) (Row.extend 12 (Row.extend 10 (Row.single c626) (Row.single c627)) (Row.extend 16 (Row.single c628) (Row.single c629)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single c630) (Row.single c631)) (Row.extend 40 (Row.single c632) (Row.single c633))) (Row.extend 64 (Row.extend 56 (Row.single c634) (Row.single c635)) (Row.extend 72 (Row.single c636) (Row.single c637))))),
   (Row.extend 90 (Row.single c638) (Row.single c639))⟩
end Iris71.Geo.Radial.Quintic.Catalog
end AgMerge_QuinticBooks3

namespace Iris71.Geo.Radial.Quintic.Catalog
theorem schedule : Schedule :=
  ⟨⟨col0_0,col1_0,col2_0,col3_0⟩,
   ⟨col0_1,col1_1,col2_1,col3_1⟩,
   ⟨col0_2,col1_2,col2_2,col3_2⟩,
   ⟨col0_3,col1_3,col2_3,col3_3⟩,
   ⟨col0_4,col1_4,col2_4,col3_4⟩⟩
end Iris71.Geo.Radial.Quintic.Catalog

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- Price every light quintic in one chord, with the same motion index and price schedule. -/
theorem quintic_prices (hl : 970 ≤ h) (hu : h ≤ 5460)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) :
    ∃ m ≤ h, Price5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C :=
  schedule.chord hl hu ch agree he
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance crossInf1Other : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance crossInf2Other : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_widthOther (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 0) f : ℚ)+1)/3612000 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT limits 0 = 3611999 := rfl
  rw [ha',haj,hai,← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  linarith only [ht₃,ht₄]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance crossInf3Other : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_countOther (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits) :
    finrank Ω (multiple c V) ≤ 277200*(wt (seedF slots 0) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  have hs : wt (seedF slots 1) f ≤ 277199 := ((box_mem slots).mp (hv hf)).2.2 1
  rw [mul_comm (wt (seedF slots 0) f+1)]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem transverse_rankOther
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 2) (generic slots Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := transverse_widthOther (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := transverse_countOther hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 0) f ≤ 3611999 := ((box_mem slots).mp (hV hf)).2.2 0
  have hl : ((wt (seedF slots 0) f:ℚ)+1)/3612000 ≤ 1 := by
    have : (wt (seedF slots 0) f:ℚ) ≤ 3611999 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {p : Parameters} {tab : Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor

theorem Survey.crossOther (ss : Survey N G C E p tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact transverse_rankOther (ss.box t) hr q u

theorem Survey.synchronizedOther (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.crossOther hi he he q u⟩
end Iris71.Geo
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance revInf1Other : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem reverse_widthOther (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits)
    (q : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 0) f : ℚ)+1)/3612000 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderS limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT limits) hb
  have hd : d 0 = spaceMass 4 (rest orderS limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT limits 0 = 3611999 := rfl
  have hi' : orderS (.inl 0) = 1 := rfl
  have hl' : rest orderS limits 0 = 277199 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 1) f:ℚ) ≤ 277199 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 277199 from ((box_mem slots).mp (hv hf)).2.2 1)
  have h₁ : (wt (seedF slots 0) f:ℚ) ≤ 3611999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3611999 from ((box_mem slots).mp (hv hf)).2.2 0)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])

theorem reverse_rankOther
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := reverse_widthOther (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 0) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr hc)]
    have hh := alignS.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignS.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderS limits 0 = 277199 := rfl
  rw [Fin.prod_univ_one,hl']
  norm_num [Fin.prod_univ_two,limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {p : Parameters} {tab : Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor

theorem Survey.reverseSynchronizedOther (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderS limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.left.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,reverse_rankOther (ss.box t) hm q u⟩
end Iris71.Geo
end
namespace Iris71.Motion
open Finset

structure Coupled (κ : Type*) (F : Motion) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type*} (I : Finset ι) (weight t N : ι → ℚ) (t₀ s b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ weight i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*weight i ≤ N i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, weight i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (t₀ < L.level i → P.pressureAt (L.level i-t₀) s b Q) ∧
      Alignment P mode U ∧
      F.FixedLayer κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂

variable {ι κ : Type*} {F : Motion} {mode : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
theorem Coupled.source (h : F.Coupled κ mode L I weight t N t₀ s b Q) :
    F.Source κ L I weight t N := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨_,_,_,_,h⟩ := h.layer J hJ hp i hi hR
  exact h.layer

end Iris71.Motion
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}

variable {Q : Motion} {t₀ b₀ : ℚ}

theorem Survey.coupleG (ss : Survey N G C E p tab)
    (hp : firstPane.FixedPressure N C tab t₀ s b₀ x)
    (h : baseLens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 3 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
  exact ⟨u.four,q.three,hp i hi hR j f hj he u,
    .base q.three hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.coupleH (ss : Survey N G C E p tab)
    (hp : firstPane.FixedPressure N C tab t₀ s b₀ x)
    (h : firstPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
  exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
    .right u.four (by simpa using u.four.rank₄),
    h.layer I hI hpos i hi hR j d hj he u⟩

theorem Survey.coupleJ (ss : Survey N G C E p tab)
    (hp : firstPane.FixedPressure N C tab t₀ s b₀ x)
    (h : secondPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
  exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
    .right q.four hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.otherG (ss : Survey N G C E p tab)
    (hp : secondPane.FixedPressure N C tab t₀ s b₀ x)
    (h : baseLens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 3 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronizedOther hi hR
  exact ⟨u.four,q.three,hp i hi hR j f hj he u,
    .base q.three hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.otherH (ss : Survey N G C E p tab)
    (hp : secondPane.FixedPressure N C tab t₀ s b₀ x)
    (h : secondPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,u⟩ := ss.right.layer i hi hR
  exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
    .right u.four (by simpa using u.four.rank₄),
    h.layer I hI hpos i hi hR j d hj he u⟩

theorem Survey.otherJ (ss : Survey N G C E p tab)
    (hp : secondPane.FixedPressure N C tab t₀ s b₀ x)
    (h : firstPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronizedOther hi hR
  exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
    .right q.four hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

/-- Either pane can witness pressure. All three directions of motion use that witness. -/
def LocalPressure (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ} (tab : Layers μ)
    (t₀ s b₀ x : ℚ) : Prop :=
  firstPane.FixedPressure N C tab t₀ s b₀ x ∨ secondPane.FixedPressure N C tab t₀ s b₀ x

theorem Survey.all_directions (ss : Survey N G C E p tab)
    (hp : LocalPressure N C tab t₀ s b₀ x) :
    (baseLens.FixedSource N C Q tab U₀ w t count → Q.Coupled ℕ 3 tab U₀ w t count t₀ s b₀ x) ∧
    (firstPane.lens.FixedSource N C Q tab U₀ w t count → Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x) ∧
    (secondPane.lens.FixedSource N C Q tab U₀ w t count → Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x) := by
  rcases hp with hp|hp
  · exact ⟨ss.coupleG hp,ss.coupleH hp,ss.coupleJ hp⟩
  exact ⟨ss.otherG hp,ss.otherJ hp,ss.otherH hp⟩

theorem Survey.local_pressure (ss : Survey N G C E p tab)
    (hp : LocalPressure N C tab t₀ s b₀ x) : Pressure tab t₀ s b₀ x := by
  rcases hp with hp|hp
  · exact hp.pressure ss.left
  exact hp.pressure ss.right
end Iris71.Geo
end
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent

def terminal (n S α β g u : ℕ) : Prop :=
  if n=2 then α+β ≤ u ∨ 4*g*β+S*(α-3*β) ≤ S*u ∨
    4*g*α+S*(3*β-α) ≤ 3*S*u
  else β*S+α*g+(α-4*β)*min (S-g) (S/4) ≤ S*u

instance (n S α β g u : ℕ) : Decidable (terminal n S α β g u) := by
  unfold terminal
  infer_instance

variable {n S α β g u : ℕ}

theorem diff (x y : ℕ) : ((x-y:ℕ):ℚ) = max 0 ((x:ℚ)-y) := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

theorem terminal.sound (hs : 0 < S) (hs' : 4 ∣ S) (hg : g ≤ S)
    (h : terminal n S α β g u) :
    (if n=2 then capThree (rat S α) (rat S β) (rat S g) else capFour (rat S α) (rat S β) (rat S g)) ≤ rat S u := by
  have hp : (0:ℚ) < S := by exact_mod_cast hs
  have step (a b : ℕ) (c : ℚ) (hc : 0 ≤ c) :
      max 0 ((a:ℚ)/S-c*(b/S)) = max 0 ((a:ℚ)-c*b)/S := by
    rw [← mul_div_assoc,← sub_div,← max_div_div_right hp.le,zero_div]
  unfold terminal at h
  unfold rat
  split at h
  · rename_i hn
    rw [if_pos hn,capThree]
    rcases h with h|h|h
    · apply min_le_of_left_le
      rw [← add_div,div_le_div_iff_of_pos_right hp]
      exact_mod_cast h
    · apply min_le_of_right_le
      apply min_le_of_left_le
      rw [step _ _ 3 (by norm_num)]
      have hc : 4*(g:ℚ)*β+S*((α-3*β:ℕ):ℚ) ≤ S*(u:ℚ) := by exact_mod_cast h
      rw [diff] at hc
      push_cast at hc
      generalize max 0 ((α:ℚ)-3*β) = term at hc ⊢
      field_simp
      linarith only [hc]
    · apply min_le_of_right_le
      apply min_le_of_right_le
      rw [← mul_div_assoc 3 (β:ℚ) (S:ℚ),← sub_div,show max 0 ((3*(β:ℚ)-α)/S) = max 0 (3*(β:ℚ)-α)/S by
        rw [← max_div_div_right hp.le,zero_div]]
      have hc : 4*(g:ℚ)*α+S*((3*β-α:ℕ):ℚ) ≤ 3*S*(u:ℚ) := by exact_mod_cast h
      rw [diff] at hc
      push_cast at hc
      generalize max 0 (3*(β:ℚ)-α) = term at hc ⊢
      field_simp
      linarith only [hc]
  · rename_i hn
    rw [if_neg hn,capFour,step _ _ 4 (by norm_num)]
    have he : ((S/4:ℕ):ℚ) = (S:ℚ)/4 := by
      apply (eq_div_iff (by norm_num : (4:ℚ) ≠ 0)).mpr
      exact_mod_cast Nat.div_mul_cancel hs'
    have hm : min (1-(g:ℚ)/S) (1/4) = min ((S:ℚ)-g) ((S:ℚ)/4)/S := by
      rw [← min_div_div_right hp.le,sub_div,div_self hp.ne']
      field_simp
    rw [hm]
    have hc : (β:ℚ)*S+α*g+((α-4*β:ℕ):ℚ)*((min (S-g) (S/4):ℕ):ℚ) ≤ S*(u:ℚ) := by
      exact_mod_cast h
    rw [diff,Nat.cast_min,Nat.cast_sub hg,he] at hc
    push_cast at hc
    generalize max 0 ((α:ℚ)-4*β) = term at hc ⊢
    field_simp
    linarith only [hc]

variable {N i a T z X₀ U m k : ℕ}
structure Proof (n N i S a T g z X₀ U m k α β u : ℕ) : Prop where
  low : 0 < X₀
  high : 0 < U
  radius : X₀*U*m^n*N ≤ i*S^(n+2)
  scale : 0 < k
  range : g ≤ S
  tilt : n*T*(S^2+k^2)*X₀+T*m*S^2 ≤ 2*n*k*(α+a)*S*X₀
  price : T*m*S ≤ 2*n*k*β*U
  cap : terminal n S α β g u
  pay : 2*n*k*(a+u) ≤ (n+2)*T*m + 2*n*k*z

def test (n N i S a T g z X₀ U m k α β u : ℕ) :=
  decide (0 < X₀ ∧ 0 < U ∧ X₀*U*m^n*N ≤ i*S^(n+2) ∧ 0 < k ∧ g ≤ S ∧
    n*T*(S^2+k^2)*X₀+T*m*S^2 ≤ 2*n*k*(α+a)*S*X₀ ∧ T*m*S ≤ 2*n*k*β*U ∧
    terminal n S α β g u ∧ 2*n*k*(a+u) ≤ (n+2)*T*m+2*n*k*z)

theorem of_test (h : test n N i S a T g z X₀ U m k α β u = true) :
    Proof n N i S a T g z X₀ U m k α β u := by
  unfold test at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := of_decide_eq_true h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem Proof.sound (h : Proof n N i S a T g z X₀ U m k α β u)
    (hn : n=2 ∨ n=3) (hN : 0 < N) (hs : 0 < S) (hd : 4 ∣ S) :
    Face n (strip N i) (rat S a) (rat S T) (rat S g) (rat S z)
      (rat S X₀) (rat S U) (rat S m) (rat S k) (rat S α) (rat S β) := by
  have hx : (0:ℚ) < X₀ := by exact_mod_cast h.low
  have hu : (0:ℚ) < U := by exact_mod_cast h.high
  have hk : (0:ℚ) < k := by exact_mod_cast h.scale
  have hp : (0:ℚ) < S := by exact_mod_cast hs
  refine ⟨hn,by unfold rat;positivity,by unfold rat;positivity,rat_nonneg _ _,?_,
    by unfold rat;positivity,rat_nonneg _ _,rat_nonneg _ _,?_,?_,?_⟩
  · have hr : (X₀:ℚ)*U*(m:ℚ)^n*N ≤ (i:ℚ)*S^(n+2) := by exact_mod_cast h.radius
    rw [pow_add] at hr
    unfold rat strip
    rw [div_pow]
    field_simp
    linarith only [hr]
  · have ht : (n:ℚ)*T*((S:ℚ)^2+(k:ℚ)^2)*X₀+T*m*(S:ℚ)^2 ≤
        2*(n:ℚ)*k*((α:ℚ)+a)*S*X₀ := by exact_mod_cast h.tilt
    unfold motionSlope rat
    field_simp
    linarith only [ht]
  · have ht : (T:ℚ)*m*S ≤ 2*(n:ℚ)*k*β*U := by exact_mod_cast h.price
    unfold rat
    field_simp
    linarith only [ht]
  · have ht : 2*(n:ℚ)*k*((a:ℚ)+u) ≤ (n+2:ℚ)*T*m + 2*n*k*(z:ℚ) := by exact_mod_cast h.pay
    have hc := terminal.sound hs hd h.range h.cap
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl)
      (by unfold rat;positivity)) ?_
    unfold rat
    field_simp
    linarith only [ht]

end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι κ : Type*} {F : Motion} {mode n : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β : ℚ}

/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem Coupled.stop (h : F.Coupled κ mode L I weight t N t₀ s b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    {i : ℕ} (hi : i < L.n) (hR : 0 < L.R i) (hρ : ρ ≤ L.R i)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (cap : ∀ P : Residual4 (L.R i),
      (t₀ < L.level i → P.pressureAt (L.level i-t₀) s b Q) →
      z < L.level i-mean J weight t → P.r₁ ≤ g)
    (f : Face n ρ a T g z X₀ U m₀ k α β) :
    L.level i ≤ mean J weight t+z := by
  obtain ⟨P,V,hp,hlink,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hR
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw
    (fun j hj => h.price j (hJ hj))
  by_contra! hz
  have h₀ := cap P hp (by linarith only [hz])
  suffices L.level i-mean J weight t ≤ z by linarith only [this,hz]
  subst n
  cases hlink with
  | base V hv => exact Face.base f hR hρ rate.scale h₀ hv hc
  | left => exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
  | right V hv => exact Face.other f hR hρ rate.scale h₀ hg hv hc
end Iris71.Motion
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι κ : Type*} {F : Motion} {mode n : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β v : ℚ}

def CanCap (t₀ s b Q ρ v g : ℚ) : Prop :=
  ∀ {R w : ℚ}, ρ < R → v < w → ∀ P : Residual4 R,
    (t₀ < w → P.pressureAt (w-t₀) s b Q) → P.r₁ ≤ g

theorem cap_one : CanCap t₀ s b Q ρ v 1 := fun _ _ P _ => P.bound

theorem Coupled.width (h : F.Coupled κ mode L I weight t N t₀ s b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    (ht : mean J weight t ≤ z) (hρ : 0 ≤ ρ)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (hv : 0 ≤ v) (cap : CanCap t₀ s b Q ρ v g)
    (f : Face n ρ a T g (v-z) X₀ U m₀ k α β) :
    L.Width ρ v := by
  refine ⟨hv,?_⟩
  intro i hi hr
  by_contra! hh
  have hc := h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
    (fun P hp _ => cap hr hh P hp) f
  linarith

def Route (n : ℕ) (t₀ s b Q ρ a T z v : ℚ) : Prop :=
  0 ≤ v ∧ ∃ g X₀ U m₀ k α β, g ≤ (1:ℚ) ∧ CanCap t₀ s b Q ρ v g ∧
    Face n ρ a T g (v-z) X₀ U m₀ k α β

theorem Coupled.average (h : F.Coupled κ mode L I weight t N t₀ s b Q)
    (rate : MotionRate F W a T) (hn : n = if mode = 3 then 2 else 3)
    {D : ℕ} (hd : 0 < D) (x : ℕ → ℚ)
    (paths : ∀ j < D, L.Width (strip D j) (x j) ∨ Route n t₀ s b Q (strip D j) a T z (x j))
    (budget : ∑ j ∈ range D, x j < (D:ℚ)*m) :
    AtMass I weight t W z := by
  intro J hJ _ hw
  by_contra! hh
  apply not_le_of_gt budget
  apply L.integrate hd
  intro j hj
  rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
  · exact hw'
  exact h.width rate hJ hw hh.le (strip_nonneg _ _) hn hg hv hc hf
end Iris71.Motion
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g t s b v r z Z₀ X₀ U m k α β u p₂ p₃ : ℕ} {Q : ℚ}

def checkCap (N i S t s b v r Z₀ g p₂ p₃ : ℕ) : Bool :=
  decide (S ≤ g ∨ t ≤ Z₀ ∧ 0 < v ∧ capTest N S s b v r (Z₀-t) g p₂ p₃ i)

theorem checkCap.sound (hn : 0 < N) (hS : S=100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : checkCap N i S t s b v r Z₀ g p₂ p₃ = true) :
    CanCap (rat S t) (rat S s) (rat S b) Q (strip N i) (rat S Z₀) (rat S g) := by
  intro R w hR hw P hP
  have hS₀ : 0 < S := by omega
  unfold checkCap at h
  rcases of_decide_eq_true h with hp|⟨ht,hv,hc⟩
  · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀ : 0 < (S:ℚ))).mpr
      (by exact_mod_cast hp))
  have htw : rat S t < w := ((rat_le hS₀).mpr ht).trans_lt hw
  exact (capTest.sound hn hS hs hb hr hv hc (hP htw) hQ hR
    (by rw [rat_sub ht];linarith only [hw])).le

def line (n N i S t s b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u : ℕ) :=
  decide (z ≤ Z₀) && checkCap N i S t s b v r Z₀ g p₂ p₃ &&
    test n N i S a T g (Z₀-z) X₀ U m k α β u

theorem line.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hS : S=100000000)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : line n N i S t s b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u = true) :
    Route n (rat S t) (rat S s) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀) := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hz,hc⟩,hf⟩ := h
  have hp : 0 < S := by omega
  have f := of_test hf
  refine ⟨rat_nonneg _ _,rat S g,rat S X₀,rat S U,rat S m,rat S k,rat S α,rat S β,
    (div_le_one (show 0 < (S:ℚ) by exact_mod_cast hp)).mpr (by exact_mod_cast f.range),
    checkCap.sound hN hS hs hb hr hQ hc,?_⟩
  rw [← rat_sub hz]
  exact f.sound hn hN hp (by rw [hS];decide)
end Iris71.Certificate.Tangent
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β : ℚ}

/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem Together.stop (h : F.Together mode L I weight t N t₀ s δ b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    {i : ℕ} (hi : i < L.n) (hR : 0 < L.R i) (hρ : ρ ≤ L.R i)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (cap : ∀ P : Residual4 (L.R i),
      (t₀ < L.level i → P.atClock (L.level i-t₀) s δ b Q) →
      z < L.level i-mean J weight t → P.r₁ ≤ g)
    (f : Face n ρ a T g z X₀ U m₀ k α β) :
    L.level i ≤ mean J weight t+z := by
  obtain ⟨P,V,hp,hlink,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hR
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw
    (fun j hj => h.price j (hJ hj))
  by_contra! hz
  have h₀ := cap P hp (by linarith only [hz])
  suffices L.level i-mean J weight t ≤ z by linarith only [this,hz]
  subst n
  cases hlink with
  | base V hv => exact Face.base f hR hρ rate.scale h₀ hv hc
  | left => exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
  | right V hv => exact Face.other f hR hρ rate.scale h₀ hg hv hc
end Iris71.Motion
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β v : ℚ}

def ClockCap (t₀ s δ b Q ρ v g : ℚ) : Prop :=
  ∀ {R w : ℚ}, ρ < R → v < w → ∀ P : Residual4 R,
    (t₀ < w → P.atClock (w-t₀) s δ b Q) → P.r₁ ≤ g

theorem cap_clock_one : ClockCap t₀ s δ b Q ρ v 1 := fun _ _ P _ => P.bound

theorem Together.width (h : F.Together mode L I weight t N t₀ s δ b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    (ht : mean J weight t ≤ z) (hρ : 0 ≤ ρ)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (hv : 0 ≤ v) (cap : ClockCap t₀ s δ b Q ρ v g)
    (f : Face n ρ a T g (v-z) X₀ U m₀ k α β) :
    L.Width ρ v := by
  refine ⟨hv,?_⟩
  intro i hi hr
  by_contra! hh
  have hc := h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
    (fun P hp _ => cap hr hh P hp) f
  linarith

def ClockRoute (n : ℕ) (t₀ s δ b Q ρ a T z v : ℚ) : Prop :=
  0 ≤ v ∧ ∃ g X₀ U m₀ k α β, g ≤ (1:ℚ) ∧ ClockCap t₀ s δ b Q ρ v g ∧
    Face n ρ a T g (v-z) X₀ U m₀ k α β

theorem Together.average (h : F.Together mode L I weight t N t₀ s δ b Q)
    (rate : MotionRate F W a T) (hn : n = if mode = 3 then 2 else 3)
    {D : ℕ} (hd : 0 < D) (x : ℕ → ℚ)
    (paths : ∀ j < D, L.Width (strip D j) (x j) ∨ ClockRoute n t₀ s δ b Q (strip D j) a T z (x j))
    (budget : ∑ j ∈ range D, x j < (D:ℚ)*m) :
    AtMass I weight t W z := by
  intro J hJ _ hw
  by_contra! hh
  apply not_le_of_gt budget
  apply L.integrate hd
  intro j hj
  rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
  · exact hw'
  exact h.width rate hJ hw hh.le (strip_nonneg _ _) hn hg hv hc hf
end Iris71.Motion
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g t s δ b v r z Z₀ X₀ U m k α β u p₂ p₃ : ℕ} {Q : ℚ}

def clockLine (n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u : ℕ) :=
  decide (z ≤ Z₀) && timedLimit N S t s δ b v r Z₀ g p₂ p₃ i &&
    test n N i S a T g (Z₀-z) X₀ U m k α β u

theorem clockLine.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hS : S=100000000)
    (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : clockLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u = true) :
    ClockRoute n (rat S t) (rat S s) (rat S δ) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀) := by
  simp only [clockLine,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hz,hc⟩,hf⟩ := h
  have hp : 0 < S := by omega
  have f := of_test hf
  refine ⟨rat_nonneg _ _,rat S g,rat S X₀,rat S U,rat S m,rat S k,rat S α,rat S β,
    (div_le_one (show 0 < (S:ℚ) by exact_mod_cast hp)).mpr (by exact_mod_cast f.range),
    fun hR hw P hP => timedLimit.sound hN hS hs hδ hδs hb hr hc hP hQ hR hw,?_⟩
  rw [← rat_sub hz]
  exact f.sound hn hN hp (by rw [hS];decide)
end Iris71.Certificate.Tangent
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Physical
open Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
open Atlas71.Crop Atlas71.Crop.Diag Koala7000.Plucker
def principal (S D w P A B h : ℕ) : ℤ :=
  36 * balance h S 178353 (131071+h) D w w (w/2) 0 0 A B +
    ((A:ℤ)+1)*(B+1)*rebate S D w P (131071+h-2*h) (S*178353) 0
theorem obtain_uniform (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) (hlift : HasMixedLift g w t h τ C)
    {S D W P : ℕ} (fit : Fits S D W P h) (hsplitC : 2*h ≤ C) :
    ∃ U, Donor D W (altitude S D W h) A₀ B₀ g w t h τ C C (principal S D W P A₀ B₀ h) U := by
  obtain ⟨_,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have low := fit.low
  have hi := fit.high
  refine ⟨impose Crt word S D W 0 0,low.trans hsplitC,le_rfl,hcap,hi,?_,?_⟩
  · have hk := fit.stop
    have hp : h < K1.p := by change h < 2130706433; omega
    exact Diag.physical_rank_up (by omega : 0 < h) hp Dpole Crt word S 178353 (131071+h)
      D W 0 0 A₀ B₀ P fit.width fit.diameter fit.size fit.start fit.stop
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact order_motion m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize (low.trans hsplitC) hcap (ih.trans_le hi)
    (Nat.sub_add_cancel ih.le).le (by rw [mul_add,← add_assoc]; exact hm)


end Atlas71.Physical.Mixed
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)

def gross (x : Stock) (J A B : ℕ) (h : ℤ) :=
  x.bank J A B h + 36*B*h*((A:ℤ)+x.D)*x.z

theorem gross_le {x : Stock} (hx : x.Verified) (J A B h : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hh : 2*h ≤ 131071+h) :
    gross x J A B h ≤ Mixed.principal x.S x.D x.W J (A-1) (B-1) h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold gross Stock.bank Mixed.principal balance rebate locBase ambBase
  rw [units,hx.count,hx.degree,hx.index,hx.rank,hc]
  push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
  have hl := mul_le_mul_of_nonneg_left hx.loss (show 0 ≤ 36*((A:ℤ)+B)*h by positivity)
  linarith only [hl]

/-- The layer weights and the denominator in the pressure table are both normalized by six. -/
def denominator : ℕ := 3120000*276800*92151602049024

structure Panel where
  x : Stock
  J : ℕ
  lo : ℕ
  top : ℕ
  simple : ℕ
  save : ℕ
  mass : ℕ
  slope : ℕ

namespace Panel
def profit (p : Panel) (h : ℤ) :=
  100000000*gross p.x p.J 3120000 276800 h -
    (p.mass:ℤ)*denominator*3*(h-p.save)*88024*6
def cost (p : Panel) (h : ℕ) := 3*(h-p.save)
def Conditions (p : Panel) : Prop :=
  p.x.D = 88021 ∧ p.x.W = 28892 ∧
  970 ≤ p.lo ∧ p.lo < p.top ∧ p.top ≤ 5460 ∧
  2*p.J ≤ p.x.W ∧ p.x.W+2*p.J ≤ p.x.D ∧ 2*p.x.S+8*p.J ≤ p.x.W+2*p.x.D ∧
  p.x.D*(131071+p.lo-2*p.lo) ≤ p.x.S*178353+p.x.W ∧
  altitude p.x.S p.x.D p.x.W p.top ≤ 6*K1.p ∧
  1000 ≤ p.slope ∧ 1000*(47284+p.lo-2*p.simple) ≤ p.slope*p.cost p.lo ∧
  p.simple ≤ p.lo ∧ 3*p.save ≤ p.lo ∧ 0 ≤ p.profit p.lo ∧ 0 ≤ p.profit p.top

instance (p : Panel) : Decidable p.Conditions := by unfold Conditions;infer_instance
structure Ready (p : Panel) : Prop where
  stock : p.x.Verified
  data : p.Conditions
variable {p : Panel} {h m : ℕ}

theorem fits (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top) :
    Fits p.x.S p.x.D p.x.W p.J h := by
  obtain ⟨_,_,hl,_,hu,hw,hd,hs,hb,ht,_⟩ := ok.data
  refine ⟨by omega,?_,hw,hd,hs,?_,by omega⟩
  · apply le_trans _ ht
    unfold altitude
    gcongr
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hb

theorem interpolate (p : Panel) (l t h : ℤ) :
    (t-l)*p.profit h=(t-h)*p.profit l+(h-l)*p.profit t := by
  unfold profit gross Stock.bank
  ring

theorem earn (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top) :
    (p.mass:ℤ)*denominator*p.cost h*88024*6 ≤
      100000000*principal p.x.S p.x.D p.x.W p.J 3119999 276799 h := by
  obtain ⟨_,_,_,h₂,_,_,_,_,_,_,_,_,_,hh,hl,hu⟩ := ok.data
  have h₀ : (p.lo:ℤ) ≤ h := by exact_mod_cast lo
  have h₁ : (h:ℤ) ≤ p.top := by exact_mod_cast hi
  have hp : 0 < (p.top:ℤ)-p.lo := sub_pos.mpr (by exact_mod_cast h₂)
  have hpr : 0 ≤ p.profit h := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [interpolate]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hl) (mul_nonneg (sub_nonneg.mpr h₀) hu)
  have he := gross_le ok.stock p.J 3120000 276800 h (by decide) (by decide) (fits ok lo hi).stop
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℤ) ≤ 100000000))
  unfold profit at hpr
  unfold cost
  push_cast [Nat.cast_sub (show p.save ≤ h by omega)]
  linarith only [hpr]

theorem covers (ok : p.Ready) (lo : p.lo ≤ h) (hm : p.simple ≤ m) :
    1000*(47284+h-2*m) ≤ p.slope*p.cost h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,hc,ht,hk,_⟩ := ok.data
  have he : p.cost h = p.cost p.lo + 3*(h-p.lo) := by unfold cost; omega
  have hτ : 47284+h-2*m ≤ (47284+p.lo-2*p.simple)+(h-p.lo) := by omega
  rw [he,Nat.mul_add]
  have hw := Nat.mul_le_mul_right (h-p.lo) hs
  linarith only [Nat.mul_le_mul_left 1000 hτ,hc,hw,Nat.zero_le (h-p.lo)]
end Panel
end Atlas71.Physical.Mixed.Numeric
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry Koala6971.Order2 Koala7000.TriNodeRank
open Koala7054.Columns
open Koala73.Slices Koala73.Slices.Orbit K1 K1_14 Module Finset
variable {h i H : ℕ} {U : Submodule L Source2}

def levelRank (H : ℕ) (U : Submodule L Source2) (h i : ℕ) : ℚ :=
  6*(Mixed.drop 88021 28892 H 3119999 276799 U h i:ℚ)/denominator

theorem drop_cap (hi : i < H) :
    6*Mixed.drop 88021 28892 H 3119999 276799 U h i ≤ denominator := by
  let W := H - (i+1)
  let T := Amb 88021 28892 3119999 276799 (131071+h)
  have le : Mixed.layer 88021 28892 H 3119999 276799 U h i ≤ T (W+1) := by
    rw [show W+1 = H-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2)
    (Mixed.layer 88021 28892 H 3119999 276799 U h i) (T W)
  have li := raw_bound (fun a => le (hf a)) ht
  have eq : Mixed.layer 88021 28892 H 3119999 276799 U h i ⊓ T W =
      Mixed.layer 88021 28892 H 3119999 276799 U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (Mixed.layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show Mixed.drop 88021 28892 H 3119999 276799 U h i = n by unfold Mixed.drop; omega]
  have he : triCount 88021 28892 28892 (28892/2) = 15356474362984 := by
    exact_mod_cast Atlas71.Physical.count
  rw [he] at li
  unfold denominator
  omega

variable {p : Panel} {g : Decoders} {t : Finset K} {w : K} {τ : ℕ}
namespace Panel

def height (p : Panel) (h : ℕ) := altitude p.x.S 88021 28892 h

def Works (p : Panel) (g : Decoders) (w : K) (t : Finset K) (h τ : ℕ) (U : Submodule L Source2) :=
  Donor 88021 28892 (p.height h) 3119999 276799 g w t h τ (p.cost h) (p.cost h)
    (principal p.x.S 88021 28892 p.J 3119999 276799 h) U

theorem funded (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ U) :
    p.mass * denominator * (p.cost h * 88024) ≤
    100000000 * 6 * finrank L (Mixed.layer 88021 28892 (p.height h) 3119999 276799 U h 0) := by
  have he := earn ok lo hi
  rw [ok.data.1,ok.data.2.1] at he
  apply Int.ofNat_le.mp
  push_cast
  linarith only [he,u.rank]

def layers (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ U) : Iris71.Layers (p.mass/100000000 : ℚ) where
  n := p.height h
  scale := (p.cost h * 88024 : ℕ)
  R := levelRank (p.height h) U h
  pos := by
    exact_mod_cast (show 0 < p.cost h*88024 by have := u.lo; omega)
  lower := fun i _ => by unfold levelRank; positivity
  upper := by
    intro i hi
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast drop_cap (U:=U) hi
  total := by
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    unfold levelRank
    rw [← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,Mixed.full_sum]
    apply (le_div_iff₀ hd).mpr
    have hq := (Nat.cast_le (α:=ℚ)).mpr (funded ok lo hi u)
    push_cast at hq ⊢
    linarith only [hq]
end Panel
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Koala73.Geometry Koala6971.Order2 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 Atlas71.Lift Iris71.Geo.Radial.Quintic

def panel0 : Panel := ⟨x88021_64486,4817,970,999,908,0,11912438,15959⟩
theorem valid0 : panel0.Ready := ⟨valid88021_64486,by decide +kernel⟩
def panel1 : Panel := ⟨x88021_64486,4817,970,999,820,21,12176043,16374⟩
theorem valid1 : panel1.Ready := ⟨valid88021_64486,by decide +kernel⟩
def panel2 : Panel := ⟨x88021_64486,4817,970,999,0,50,12559854,17484⟩
theorem valid2 : panel2.Ready := ⟨valid88021_64486,by decide +kernel⟩
def panel3 : Panel := ⟨x88021_64487,4786,1000,1467,0,0,12087628,16095⟩
theorem valid3 : panel3.Ready := ⟨valid88021_64487,by decide +kernel⟩
def panel4 : Panel := ⟨x88021_64504,4309,1468,5460,0,0,13895017,11070⟩
theorem valid4 : panel4.Ready := ⟨valid88021_64504,by decide +kernel⟩

variable {r : I → K} {g f : Decoders} {t : Finset K} {w : K} {B V : Polynomial K}
variable {h a m : ℕ} {p : Panel}

def Panel.matches (p : Panel) (h m : ℕ) : Prop :=
  p.lo ≤ h ∧ h ≤ p.top ∧ p.simple ≤ m ∧ 3*p.save+m ≤ h

def bill (h m : ℕ) := 47284+h-2*m

def panel (h m : ℕ) := if h ≤ 999 then
  if 908 ≤ m then panel0 else if 820 ≤ m then panel1 else panel2
  else if h ≤ 1467 then panel3 else panel4

theorem selection (hl : 970 ≤ h) (hu : h ≤ 5460) (hm : m ≤ h) :
    (panel h m).Ready ∧ (panel h m).matches h m := by
  unfold panel
  split_ifs
  · exact ⟨valid0,by simp [Panel.matches,panel0];omega⟩
  · exact ⟨valid1,by simp [Panel.matches,panel1];omega⟩
  · exact ⟨valid2,by simp [Panel.matches,panel2];omega⟩
  · exact ⟨valid3,by simp [Panel.matches,panel3];omega⟩
  · exact ⟨valid4,by simp [Panel.matches,panel4];omega⟩

theorem Panel.obtain_layer (ok : p.Ready) (hh : p.matches h m) (hm : m ≤ h)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g w t h τ C) :
    ∃ U, p.Works g w t h (bill h m) U := by
  obtain ⟨hl,hu,_,hk⟩ := hh
  have fit := Panel.fits ok hl hu
  have stop := ok.data.2.2.2.2.1
  rw [ok.data.1,ok.data.2.1] at fit
  have hc : 2*h+m ≤ p.cost h := by unfold cost;omega
  have he' : p.cost h ≤ bill h m := by unfold cost bill;omega
  have hx := lif (p.cost h) (bill h m) hc he' (by unfold bill;omega)
  exact obtain_uniform 3119999 276799 ch agree he hx fit (by omega)

def CommonLift (g : Decoders) (w : K) (t : Finset K) (h m : ℕ) : Prop :=
  ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C

theorem supply72 (hl : 970 ≤ h) (hu : h ≤ 5460)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) :
    ∃ m ≤ h, (Catalog.Price5 g w t h m ∧ CommonLift g w t h m) ∧ (panel h m).Ready ∧ (panel h m).matches h m ∧
      ∃ U, (panel h m).Works g w t h (bill h m) U := by
  obtain ⟨m,hm,pr,lf⟩ := quintic_prices hl hu ch agree he
  obtain ⟨ok,hh⟩ := selection hl hu hm
  exact ⟨m,hm,⟨pr,lf⟩,ok,hh,Panel.obtain_layer ok hh hm ch agree he lf⟩
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
def limits : Fin 2 → ℕ := ![3119999,276799]
def weights (p : Panel) (h : ℕ) := loadWeights (p.cost h*p.slope) (p.cost h*1000)
structure View (p : Panel) (h m : ℕ) : Prop where
  ok : p.Ready
  place : p.matches h m
  cap : p.height h ≤ 6*K1.p
namespace View
theorem dominates (s : View p h m) (j : Fin 5) :
    1000 * windowWeights (bill h m) (p.cost h) (p.cost h) j ≤ weights p h j := by
  have hc := Panel.covers s.ok s.place.1 s.place.2.2.1
  rw [mul_comm p.slope] at hc
  fin_cases j <;> simp [weights,windowWeights,loadWeights,bill] <;> first | exact hc | exact (mul_comm _ _).le
theorem le (s : View p h m) (j : Fin 5) : p.cost h*1000 ≤ weights p h j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := s.ok.data
  fin_cases j <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
theorem low (s : View p h m) : 6 ≤ p.cost h := by
  have := s.place.1
  have := s.place.2.2.2
  have := s.ok.data.2.2.1
  unfold Panel.cost
  omega
theorem positive (s : View p h m) (j : Fin 5) : 0 < weights p h j := by
  have := s.low
  exact lt_of_lt_of_le (by omega) (s.le j)
def net (s : View p h m) (g : Decoders) (w : K) (t : Finset K) : Net Ω (Fin 5) :=
  filtration slots limits (marks5 g w t) (1000*p.height h) s.positive
theorem valid (s : View p h m) : (s.net g w t).Valid p7000 := by
  intro j
  have hq : p.height h ≤ p7000*p.cost h := by
    have := s.cap
    rw [mul_comm 6] at this
    exact this.trans (Nat.mul_le_mul_left K1.p s.low)
  refine le_trans ?_ (Nat.mul_le_mul_left p7000 (s.le j))
  change 1000*p.height h ≤ _
  rw [mul_comm 1000,mul_assoc p7000 _ 1000 |>.symm]
  exact Nat.mul_le_mul_right 1000 hq
theorem sample (s : View p h m) (hz : z ∈ t) :
    (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z))) = 0 :=
  sample_top slots limits (marks5 g w t) ⟨z,hz,rfl⟩ (1000*p.height h) s.positive
theorem rank_at (r : View p h m) (s : p.Works g w t h (bill h m) U)
    (hi : i < p.height h) :
    Mixed.drop 88021 28892 (p.height h) 3119999 276799 U h i ≤
      finrank Ω ((r.net g w t).V (1000*(i+1))) := by
  obtain ⟨f,hf,li⟩ := Mixed.choose_layer (U:=U) (D₀:=88021) (W₀:=28892)
    (A₀:=3119999) (B₀:=276799) (h:=h) hi
  refine sections_rank slots limits (marks5 g w t) MonomialOrder.lex _ (entry ∘ f)
    (entry_independent li) (fun j => Mixed.entry_box (hf j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,(Donor.level_order s hi (hf j) hz).raise 1000 r.dominates⟩
end View
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
abbrev full (r : View p h m) (g : Decoders) (w : K) (t : Finset K) (i : ℕ) :=
  sections slots limits (marks5 g w t) (weights p h) (1000*(i+1))
theorem bound_at (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h) :
    levelRank (p.height h) U h i ≤ 6 * (finrank Ω (full r g w t i):ℚ) /
      (92151602049024 * ∏ j, ((limits j:ℚ)+1)) := by
  have hx : (92151602049024 * ∏ j, ((limits j:ℚ)+1)) = (denominator:ℚ) := by
    norm_num [limits,Fin.prod_univ_two,denominator]
  rw [hx,levelRank]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.rank_at s hi)) (by norm_num)
theorem five (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData slots limits (full r g w t i) 5 (levelRank (p.height h) U h i) d := by
  have hv := r.bound_at s hi
  refine data_exists MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) ?_ hv
  intro hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
  exact not_lt_of_ge hv hr
theorem three (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (full r g w t i)) 3 (levelRank (p.height h) U h i) d :=
  alignBoth.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourS (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (full r g w t i)) 4 (levelRank (p.height h) U h i) d :=
  alignS.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourT (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (full r g w t i)) 4 (levelRank (p.height h) U h i) d :=
  alignT.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)

end View
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View

variable {μ : ℚ} {rows : Iris71.Layers μ}
structure Pattern (p : Panel) (U : Submodule L Source2) (h : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  num : rows.n = p.height h
  weight : rows.scale = (p.cost h*88024:ℕ)
  rank : rows.R = levelRank (p.height h) U h

def rowsOf (r : View p h m) (u : p.Works g w t h (bill h m) U) :=
  Panel.layers r.ok r.place.1 r.place.2.1 u

theorem pattern (r : View p h m) (u : p.Works g w t h (bill h m) U) :
    Pattern p U h (r.rowsOf u) := ⟨rfl,rfl,rfl⟩

theorem factor_pos (r : View p h m) : 0 < factor (p.cost h*1000) := by
  have hh : 0 < p.cost h := by have := r.low;omega
  unfold factor; positivity
theorem level (r : View p h m) (link : Pattern p U h rows) (i : ℕ) :
    ((1000*(i+1):ℕ):ℚ)/factor (p.cost h*1000) = rows.level i := by
  rw [Iris71.Layers.level,link.weight,factor]
  have hh : 0 < p.cost h := by have := r.low;omega
  push_cast
  field_simp
  <;> ring
theorem box (r : View p h m) (g w t j) :
    (r.net g w t).V j ≤ boxSpace slots Ω 88021 28892 limits := sections_le _ _ _ _ _
variable {τ κ F : Type} [Fintype τ] [Fintype κ] [Field F] [Algebra Ω F]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {lim : κ → ℕ} {n : ℕ}
variable {π : R →ₐ[Ω] MvPolynomial τ F}
theorem focus (r : View p h m) (link : Pattern p U h rows)
    (hc : ∀ j, liftSystem F π ((r.net g w t).V j) ≤ boxSpace E F 88021 28892 lim)
    (hd : ∀ i < p.height h, 0 < levelRank (p.height h) U h i →
      ∃ d, LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank (p.height h) U h i) d) :
    Focus (r.net g w t) π E lim (factor (p.cost h*1000)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [link.num] at hi
  rw [link.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨1000*(i+1),d,Nat.mul_le_mul_left 1000 hi,r.level link i,hd'⟩
theorem eyesS (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => r.fourS s hi)
theorem eyesT (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => r.fourT s hi)
theorem eyesBoth (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (p.cost h*1000)) 3 rows :=
  r.focus link (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => r.three s hi)
theorem eyesAll (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
    Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (p.cost h*1000)) 5 rows :=
  r.focus link (fun j => by rw [sameSystem];exact r.box g w t j) (fun _ hi => by rw [sameSystem];exact r.five s hi)

end View
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
theorem weigh (r : View p h m) (g w t) : Weigh (r.net g w t) (p.cost h*p.slope) (p.cost h*1000) := by
  refine ⟨r.valid,?_,r.le,?_,rfl,rfl⟩
  · intro i
    change weights p h i ≤ _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := r.ok.data
    fin_cases i <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
  · intro i;fin_cases i <;> rfl
theorem read (r : View p h m) (u : p.Works g w t h (bill h m) U) :
    WindowSurvey (r.net g w t) (p.cost h*p.slope) (p.cost h*1000)
      (p.slope/1000) (M:=p.mass) (r.rowsOf u) := by
  have hh : 0 < p.cost h := by have := r.low;omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := r.ok.data
  have ha : 0 < p.slope := by omega
  refine ⟨r.weigh g w t,⟨by positivity,by positivity,?_⟩,r.box g w t,
    r.eyesAll u (r.pattern u),r.eyesBoth u (r.pattern u),
    r.eyesS u (r.pattern u),r.eyesT u (r.pattern u),?_⟩
  · push_cast;field_simp
  intro i hi
  exact ⟨1000*(i+1),r.level (r.pattern u) i,r.bound_at u hi⟩

theorem meter (r : View p h m) (u : p.Works g w t h (bill h m) U) :
    Meter (r.net g w t) (h-p.save) 1000 (M:=p.mass) (r.rowsOf u) := by
  have hh := r.low
  unfold Panel.cost at hh
  refine ⟨by omega,by decide,rfl,r.box g w t,fun i hi => Nat.mul_le_mul_left 1000 hi,?_⟩
  intro i hi
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (r.rank_at u hi)) (by norm_num)) (Nat.cast_nonneg _)

def Picked (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (p : Panel) (f k : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val p.mass)) (i j : Bin),
    Selection N (p.cost h*p.slope) (p.cost h*1000) (p.slope/1000:ℚ) rows f (Settlement.lane k) i j ∧
    (Settlement.mkFrame p.mass p.slope i j).safe (Settlement.price k i) ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem select0 (r : View panel0 h m) (u : panel0.Works g w t h (bill h m) U) :
    Picked g w t h panel0 6199157 0 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds0 (r.meter u) (G:=(panel0.cost h*panel0.slope))
    (by change 3*(h-0)*15959 ≤ 1000*(48*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited0 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select1 (r : View panel1 h m) (u : panel1.Works g w t h (bill h m) U) :
    Picked g w t h panel1 6292167 1 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds1 (r.meter u) (G:=(panel1.cost h*panel1.slope))
    (by change 3*(h-21)*16374 ≤ 1000*(52*(h-21));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited1 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select2 (r : View panel2 h m) (u : panel2.Works g w t h (bill h m) U) :
    Picked g w t h panel2 6413170 2 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds2 (r.meter u) (G:=(panel2.cost h*panel2.slope))
    (by change 3*(h-50)*17484 ≤ 1000*(53*(h-50));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited2 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select3 (r : View panel3 h m) (u : panel3.Works g w t h (bill h m) U) :
    Picked g w t h panel3 6199157 3 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds3 (r.meter u) (G:=(panel3.cost h*panel3.slope))
    (by change 3*(h-0)*16095 ≤ 1000*(49*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited3 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select4 (r : View panel4 h m) (u : panel4.Works g w t h (bill h m) U) :
    Picked g w t h panel4 6199157 4 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds4 (r.meter u) (G:=(panel4.cost h*panel4.slope))
    (by change 3*(h-0)*11070 ≤ 1000*(34*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited4 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

end View
open View
def Five (g : Decoders) (w : K) (t : Finset K) (h m : ℕ) :=
  if h ≤ 999 then
    if 908 ≤ m then Picked g w t h panel0 6199157 0 else
    if 820 ≤ m then Picked g w t h panel1 6292167 1 else
    Picked g w t h panel2 6413170 2
  else if h ≤ 1467 then Picked g w t h panel3 6199157 3 else
    Picked g w t h panel4 6199157 4

open Iris71.Geo.Radial.Quintic
variable {r : Koala73.Protocol.I → K1.K} {f : Decoders} {B V : Polynomial K1.K} {a : ℕ}

/-- One lift determines both the divisor prices and the pressure window. -/
theorem passage (hl : 970 ≤ h) (hu : h ≤ 5460)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) :
    ∃ m ≤ h, (Catalog.Price5 g w t h m ∧ CommonLift g w t h m) ∧ Five g w t h m := by
  obtain ⟨m,hm,pr,ok,hh,U,u⟩ := supply72 hl hu ch agree he
  refine ⟨m,hm,pr,?_⟩
  have v : View (panel h m) h m := ⟨ok,hh,Donor.hi u⟩
  clear ok hh
  unfold Five
  unfold panel at v u
  split_ifs at v u ⊢
  · exact v.select0 u
  · exact v.select1 u
  · exact v.select2 u
  · exact v.select3 u
  · exact v.select4 u
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

def band (h m : ℕ) := if h ≤ 999 then
    if 908 ≤ m then 0 else if 820 ≤ m then 1 else 2
  else if h ≤ 1467 then 3 else 4

def advance (k : ℕ) := if k = 1 then 6292167 else if k = 2 then 6413170 else 6199157

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

theorem open_five (d : Five g w t h m) :
    band h m ≤ 4 ∧ View.Picked g w t h (panel h m) (advance (band h m)) (band h m) := by
  unfold band panel
  unfold Five at d
  split_ifs at d ⊢ <;> exact ⟨by decide,d⟩

/-- Geometric information used in forming a list of components. All the pricing and
    motion assertions here refer to a single chord and a single selected window. -/
structure Scene (g : Decoders) (w : K) (t : Finset K) (h m : ℕ)
    (N : Net Ω (Fin 5)) (rows : Layers (Dual.val (panel h m).mass)) (i j : Bin) : Prop where
  data : ∃ (r : I → K) (B V : Polynomial K) (f : Decoders) (a : ℕ),
    Chord r g t B V f a w ∧ (∀ z ∈ t, 178353 ≤ (marks r (g z)).card) ∧ a+h=B.natDegree
  count : 250590000000000000 = t.card
  low : 970 ≤ h
  high : h ≤ 5460
  simple : m ≤ h
  five : Catalog.Price5 g w t h m ∧ CommonLift g w t h m
  sel : Selection N ((panel h m).cost h*(panel h m).slope) ((panel h m).cost h*1000)
    ((panel h m).slope/1000) rows (advance (band h m)) (Settlement.lane (band h m)) i j
  hits : ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

def Collected : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    Nonempty (Ledger N ((panel h m).cost h*1000) (panel h m).mass (panel h m).slope (band h m)
      ((panel h m).slope/1000) i j t.card)

theorem exclude72 (hcol : Collected) (c : Chord r g t B V f a w)
    (hn : 250590000000000000 = t.card)
    (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (lo : a + 970 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5460) : False := by
  let h := B.natDegree-a
  have hl : 970 ≤ h := by unfold h;omega
  have hu : h ≤ 5460 := by unfold h;omega
  have he : a+h=B.natDegree := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,hl,hu,hm,pr,hw,hz⟩
  obtain ⟨ledger⟩ := hcol scene
  exact (ledger.bound hk hw hf).not_ge hn.le
end Atlas71.Physical.Mixed.Numeric
end
end
