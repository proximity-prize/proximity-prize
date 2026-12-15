import ProximityPrize.SubmissionLower.Fast012
import ProximityPrize.SubmissionLower.Proof04Chart

/-!
# Isolated rational points on a filtered complete intersection

Contract from the local rings of the selected points after each cut.
This allows components elsewhere to be improper. At a selected point
the equations are a system of parameters. Putting the high-order
equation last gives a lower bound for the local length. Putting the
two test equations last gives the filtered upper bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve14
noncomputable section
open Part23
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight principalCut_cycleLength_ge)
open IsLocalRing RingTheory.Sequence
open K1_13_7_5_3_3_2_2 (weaklyRegular_of_parameters)
open scoped Pointwise

section Parameters
open MvPolynomial Ideal
variable {k:Type} [Field k] {n:ℕ}

def rational (y:Fin n → k):=RingHom.ker (MvPolynomial.eval y)
theorem rational_prime (y:Fin n → k): (rational y).IsPrime:=RingHom.ker_isPrime _
attribute [local instance] rational_prime

/- The coordinate sequence argument in Fast070 at 26c6d07, with
arbitrary dimension and the original ground field. -/
private theorem variable_cancel {s:Set (Fin n)} {i:Fin n}
    (hi:i ∉ s) (p:Jets k n)
    (hp:MvPolynomial.X i * p ∈ span (MvPolynomial.X '' s)) :
    p ∈ span (MvPolynomial.X '' s):=by
  rw [mem_ideal_span_X_image] at hp ⊢
  intro m hm
  have hcoeff:=coeff_X_mul m i p
  have hmem:Finsupp.single i 1 + m ∈ (MvPolynomial.X i * p).support:=
    mem_support_iff.mpr (hcoeff.trans_ne (mem_support_iff.mp hm))
  obtain ⟨j,hj,hne⟩:=hp _ hmem
  have hij:i ≠ j:=fun e => hi (e.symm ▸ hj)
  exact ⟨j,hj,by simpa [Finsupp.add_apply,Finsupp.single_apply,hij] using hne⟩

private noncomputable abbrev coord (k:Type) [Field k] (n:ℕ):Fin n → Jets k n:=
  MvPolynomial.X

private theorem variables_regular (k:Type) [Field k] (n:ℕ) :
    IsWeaklyRegular (Jets k n) (List.ofFn (coord k n)):=by
  classical
  refine ⟨?_⟩
  intro m hm
  have hm' :m < n:=by simpa using hm
  let s:Set (Fin n):= {j | j.val < m}
  have hprev:Ideal.ofList ((List.ofFn (coord k n)).take m) •
      (⊤ :Submodule (Jets k n) (Jets k n)) = span (coord k n '' s):=by
    rw [Ideal.smul_eq_mul,Ideal.mul_top,← Fin.ofFn_take_eq_take_ofFn hm'.le]
    apply congrArg (Ideal.span:Set (Jets k n) → Ideal (Jets k n))
    ext p
    change p ∈ List.ofFn (Fin.take m hm'.le (coord k n)) ↔ p ∈ coord k n '' s
    rw [List.mem_ofFn]
    exact ⟨fun ⟨j,hj⟩ => ⟨Fin.castLE hm'.le j,j.isLt,hj⟩,
      fun ⟨j,hj,he⟩ => ⟨⟨j.val,hj⟩,he⟩⟩
  rw [hprev]
  simpa only [List.getElem_ofFn] using
    (isSMulRegular_quotient_iff_mem_of_smul_mem (span (coord k n '' s))
      (coord k n ⟨m,hm'⟩)).mpr
      (variable_cancel (s:=s) (i:= ⟨m,hm'⟩) (Nat.lt_irrefl m))

private def translation (y:Fin n → k):Jets k n ≃ₐ[k] Jets k n:=
  AlgEquiv.ofAlgHom (aeval (fun i => coord k n i - C (y i)))
    (aeval (fun i => coord k n i + C (y i)))
    (MvPolynomial.algHom_ext (fun i => by simp [coord]))
    (MvPolynomial.algHom_ext (fun i => by simp [coord]))

private theorem parameters (y:Fin n → k) (xs:List (Jets k n))
    (hlen:xs.length = n) (hm: (Ideal.ofList xs).IsMinimalPrime (rational y)) :
    IsWeaklyRegular (Localization.AtPrime (rational y))
      (xs.map (algebraMap (Jets k n) (Localization.AtPrime (rational y)))):=by
  let e:= (translation y).toRingEquiv
  let rs:=List.ofFn (coord k n)
  let P:=rational y
  let L:=Localization.AtPrime P
  let j:=algebraMap (Jets k n) L
  have hcongr:List.Forall₂ (fun (r s:Jets k n) => ∀ x:Jets k n,e (r • x) = s • e x)
      rs (rs.map e):=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => e.map_mul r x)
  have hwr:IsWeaklyRegular (Jets k n) (rs.map e):=
    (e.toAddEquiv.isWeaklyRegular_congr hcongr).mp (variables_regular k n)
  have hin (a:Jets k n) (ha:a ∈ rs.map e):a ∈ P:=by
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hw
    change MvPolynomial.eval y (aeval (fun l => coord k n l - C (y l)) (coord k n i)) = 0
    simp [coord]
  have href:IsRegular L ((rs.map e).map j):=
    hwr.isRegular_of_isLocalization_of_mem L P hin
  refine weaklyRegular_of_parameters _ _ (by simp [rs,hlen]) ?_ href ?_
  · intro a ha
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ha
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P w).mpr (hin w hw)
  · have hmap:Ideal.ofList (xs.map j) = (Ideal.ofList xs).map j:=by rw [Ideal.map_ofList]
    change (Ideal.ofList (xs.map j)).radical = maximalIdeal L
    rw [hmap,IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L P _ hm]
    exact Localization.AtPrime.map_eq_maximalIdeal

theorem cancel_at (y:Fin n → k) (xs ys:List (Jets k n)) (x:Jets k n)
    (hlen: (xs ++ [x] ++ ys).length = n)
    (hm: (Ideal.ofList (xs ++ [x] ++ ys)).IsMinimalPrime (rational y)) :
    let j:=algebraMap (Jets k n) (Localization.AtPrime (rational y))
    RegularMod ((Ideal.ofList xs).map j) (j x):=by
  let L:=Localization.AtPrime (rational y)
  let j:=algebraMap (Jets k n) L
  have hr:IsWeaklyRegular L (xs.map j ++ [j x] ++ ys.map j):=by
    simpa only [List.map_append,List.map_cons,List.map_nil] using parameters y _ hlen hm
  have hp:= ((isWeaklyRegular_append_iff L (xs.map j ++ [j x]) (ys.map j)).mp hr).1
  have hc:= ((isWeaklyRegular_append_iff L (xs.map j) [j x]).mp hp).2
  have hd:= (isWeaklyRegular_singleton_iff _ _).mp hc
  have hmap:Ideal.ofList (xs.map j) = (Ideal.ofList xs).map j:=by rw [Ideal.map_ofList]
  rw [Ideal.smul_eq_mul,Ideal.mul_top,hmap] at hd
  exact fun _ h => mem_of_isSMulRegular_quotient_of_smul_mem hd h

end Parameters

section Restrictions
attribute [local instance] rational_prime
variable {k:Type} [Field k] {n:ℕ} {α:Type*}
  (A:Finset α) («Y» :α → Fin n → k)

/-- An intersection of contractions, with no reduction of the ideals. -/
def atMarks (J:Ideal (Jets k n)):Ideal (Jets k n):=
  ⨅ a ∈ A,(J.map (algebraMap _ (Localization.AtPrime (rational («Y» a))))).comap
    (algebraMap _ (Localization.AtPrime (rational («Y» a))))

theorem mem_atMarks {J:Ideal (Jets k n)} {x:Jets k n} :
    x ∈ atMarks A «Y» J ↔ ∀ a ∈ A,
      let j:=algebraMap (Jets k n) (Localization.AtPrime (rational («Y» a)))
      j x ∈ J.map j:=by
  simp only [atMarks,Ideal.mem_iInf,Ideal.mem_comap]

theorem le_atMarks (J:Ideal (Jets k n)):J ≤ atMarks A «Y» J:=
  fun _ hx => (mem_atMarks A «Y»).mpr fun _ _ => Ideal.mem_map_of_mem _ hx

theorem atMarks_mono {I J:Ideal (Jets k n)} (h:I ≤ J) :
    atMarks A «Y» I ≤ atMarks A «Y» J:=
  fun _ hx => (mem_atMarks A «Y»).mpr fun a ha =>
    Ideal.map_mono h ((mem_atMarks A «Y»).mp hx a ha)

theorem atMarks_sup (J:Ideal (Jets k n)) (x:Jets k n) :
    atMarks A «Y» J ⊔ Ideal.span {x} ≤ atMarks A «Y» (J ⊔ Ideal.span {x}):=
  sup_le (atMarks_mono A «Y» le_sup_left) (le_sup_right.trans (le_atMarks _ _ _))

theorem atMarks_map (J:Ideal (Jets k n)) {a:α} (ha:a ∈ A) :
    let j:=algebraMap (Jets k n) (Localization.AtPrime (rational («Y» a)))
    (atMarks A «Y» J).map j = J.map j:=
  le_antisymm (Ideal.map_le_iff_le_comap.mpr
    (fun _ hx => (mem_atMarks A «Y»).mp hx a ha)) (Ideal.map_mono (le_atMarks A «Y» J))

theorem atMarks_le {J:Ideal (Jets k n)} {a:α} (ha:a ∈ A)
    (h:J ≤ rational («Y» a)):atMarks A «Y» J ≤ rational («Y» a):=by
  let P:=rational («Y» a)
  let L:=Localization.AtPrime P
  intro x hx
  apply (IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).mp
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I:=P)]
  exact Ideal.map_mono h ((mem_atMarks A «Y»).mp hx a ha)

theorem sat_le_atMarks (d:Jets k n) (J:Ideal (Jets k n))
    (hd: ∀ a ∈ A,d ∉ rational («Y» a)) :
    Proof04.sat d J ≤ atMarks A «Y» J:=by
  intro x hx
  obtain ⟨m,hm⟩:=Proof04.mem_sat.mp hx
  apply (mem_atMarks A «Y»).mpr
  intro a ha
  let P:=rational («Y» a)
  let L:=Localization.AtPrime P
  let j:=algebraMap (Jets k n) L
  have h:=Ideal.mem_map_of_mem j hm
  rw [map_mul,map_pow] at h
  exact ((J.map j).unit_mul_mem_iff_mem
    (((IsLocalization.AtPrime.isUnit_to_map_iff L P d).mpr (hd a ha)).pow m)).mp h

theorem regular_atMarks (xs ys:List (Jets k n)) (x:Jets k n)
    (hlen: (xs ++ [x] ++ ys).length = n)
    (hm: ∀ a ∈ A,(Ideal.ofList (xs ++ [x] ++ ys)).IsMinimalPrime (rational («Y» a))) :
    RegularMod (atMarks A «Y» (Ideal.ofList xs)) x:=by
  intro z hz
  apply (mem_atMarks A «Y»).mpr
  intro a ha
  have h:= (mem_atMarks A «Y»).mp hz a ha
  change algebraMap _ (Localization.AtPrime (rational («Y» a))) (x * z) ∈
      (Ideal.ofList xs).map (algebraMap _ (Localization.AtPrime (rational («Y» a)))) at h
  rw [map_mul] at h
  exact cancel_at («Y» a) xs ys x hlen (hm a ha) _ h

theorem atMarks_weight (J:Ideal (Jets k n)) {a:α} (ha:a ∈ A) :
    cycleWeight (atMarks A «Y» J) (rational («Y» a)) = cycleWeight J (rational («Y» a)):=by
  simp only [cycleWeight,dite_eq_left (rational_prime («Y» a)),cycleLength]
  rw [atMarks_map A «Y» J ha]

end Restrictions

section LowerLength
variable {k R:Type*} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]

/-- A regular last equation of high point order forces large length even
if the preceding curve is reducible or nonreduced. -/
theorem weight_of_order (V:Slices k R) {I M:Ideal R} {u:R} {m:ℕ}
    (hu:RegularMod I u) (hm: (I ⊔ Ideal.span {u}).IsMinimalPrime M)
    (ho:u ∈ M ^ m):m ≤ cycleWeight (I ⊔ Ideal.span {u}) M:=by
  letI:=hm.isPrime
  obtain ⟨P,hP,hPM⟩:=Ideal.exists_minimalPrimes_le (le_sup_left.trans hm.le:I ≤ M)
  letI:=hP.isPrime
  have hr:IsSMulRegular (R ⧸ I) u:=
    (isSMulRegular_quotient_iff_mem_of_smul_mem I u).mpr hu
  have hnot:u ∉ P:=by
    apply hr.notMem_of_mem_minimalPrimes
    rw [Ideal.annihilator_quotient]
    exact hP
  have hin:I ⊔ Ideal.span {u} ≤ P ⊔ Ideal.span {u}:=sup_le_sup_right hP.le _
  have hmin: (P ⊔ Ideal.span {u}).IsMinimalPrime M:=by
    refine ⟨⟨hm.isPrime,sup_le hPM (le_sup_right.trans hm.le)⟩,?_⟩
    exact fun Q hQ hQM => hm.2 ⟨hQ.1,hin.trans hQ.2⟩ hQM
  let L:=Localization.AtPrime M
  let j:=algebraMap R L
  have hord:j u ∈ maximalIdeal L ^ m:=by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I:=M),← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ho
  have low:=principalCut_cycleLength_ge hnot hmin hord
  have inc: (I ⊔ Ideal.span {u}).map j ≤ (P ⊔ Ideal.span {u}).map j:=Ideal.map_mono hin
  have high:cycleLength (P ⊔ Ideal.span {u}) M ≤ cycleLength (I ⊔ Ideal.span {u}) M:=
    Module.length_le_of_surjective (Submodule.factor inc) (Submodule.factor_surjective inc)
  have hf:= (prime_filtration V _ ∅ (by simp)).1 M hm
  have e: (cycleWeight (I ⊔ Ideal.span {u}) M:ℕ∞) = cycleLength (I ⊔ Ideal.span {u}) M:=by
    simp only [cycleWeight,dite_eq_left hm.isPrime]
    exact ENat.natCast_toNat hf
  exact ENat.natCast_le_natCast.mp (by rw [e]; exact low.trans high)

end LowerLength

section Points
open Finset
attribute [local instance] rational_prime
variable {k:Type} [Field k] {n:ℕ} {α:Type*}
    {A:Finset α} {«Y» :α → Fin n → k} {V:Slices k (Jets k n)}
    {J:Ideal (Jets k n)} {B:ℝ}

theorem rational_inj {y z:Fin n → k} (h:rational y = rational z):y = z:=by
  funext i
  have hm:MvPolynomial.X i - MvPolynomial.C (y i) ∈ rational y:=by
    simp [rational,RingHom.mem_ker]
  rw [h] at hm
  have hz:z i = y i:=by simpa [rational,RingHom.mem_ker,sub_eq_zero] using hm
  exact hz.symm

private theorem point_lower (one:1 ∈ V.space 0) (y:Fin n → k) :
    Lower V (rational y) 0 1:=by
  refine ⟨zero_le_one,0,fun m => ?_⟩
  let P:=rational y
  let z:imageSlice P (V.space (m+0)):=
    ⟨Ideal.Quotient.mk P 1,1,V.mono (Nat.zero_le _) one,rfl⟩
  have hz:z ≠ 0:=by
    intro e
    have he:Ideal.Quotient.mk P 1 = 0:=congrArg Subtype.val e
    exact (rational_prime y).ne_top (P.eq_top_of_isUnit_mem
      (Ideal.Quotient.eq_zero_iff_mem.mp he) isUnit_one)
  letI:Nontrivial (imageSlice P (V.space (m+0))):= ⟨z,0,hz⟩
  have low:1 ≤ H V (rational y) (m+0):=Module.finrank_pos
  simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using
    (Nat.cast_le (α:=ℝ)).mpr low

theorem count_points (one:1 ∈ V.space 0)
    (inj:Set.InjOn «Y» (A:Set α))
    (hm: ∀ a ∈ A,J.IsMinimalPrime (rational («Y» a)))
    (hu:Upper V (atMarks A «Y» J) 0 B) {m:ℕ}
    (low: ∀ a ∈ A,m ≤ cycleWeight J (rational («Y» a))) :
    (A.card:ℝ) * m ≤ B:=by
  classical
  let M:=fun a => rational («Y» a)
  have hM:Set.InjOn M (A:Set α):=fun _ ha _ hb e => inj ha hb (rational_inj e)
  have hmin (a:α) (ha:a ∈ A): (atMarks A «Y» J).IsMinimalPrime (M a):=by
    refine ⟨⟨(hm a ha).isPrime,atMarks_le A «Y» ha (hm a ha).le⟩,?_⟩
    exact fun P hP hp => (hm a ha).2 ⟨hP.1,(le_atMarks A «Y» J).trans hP.2⟩ hp
  have hp (P:Ideal (Jets k n)) (hP:P ∈ A.image M) :
      (atMarks A «Y» J).IsMinimalPrime P:=by
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hP
    exact hmin a ha
  have high:=prime_budget V _ _ hp hu
  rw [sum_image hM] at high
  rw [show (A.card:ℝ) * m = ∑ _a ∈ A,(m:ℝ) by rw [sum_const,nsmul_eq_mul]]
  refine (sum_le_sum ?_).trans high
  intro a ha
  have hδ:1 ≤ delta V (M a) 0:=
    (hu.of_le (hmin a ha).le).at_delta 1 (point_lower one («Y» a))
  have e:cycleWeight (atMarks A «Y» J) (M a) = cycleWeight J (M a):=
    atMarks_weight A «Y» J ha
  rw [e]
  exact (Nat.cast_le.mpr (low a ha)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hδ)

/-- Reorder a complete intersection so the prescribed order is in the
last slot. Only isolated points on the chosen set are required. -/
theorem point_order (V:Slices k (Jets k n)) (A:Finset α) («Y» :α → Fin n → k)
    (xs:List (Jets k n)) (u:Jets k n) (hlen: (xs ++ [u]).length = n)
    (hm: ∀ a ∈ A,(Ideal.ofList xs ⊔ Ideal.span {u}).IsMinimalPrime (rational («Y» a)))
    {m:ℕ} {a:α} (ha:a ∈ A) (ho:u ∈ rational («Y» a) ^ m) :
    m ≤ cycleWeight (Ideal.ofList xs ⊔ Ideal.span {u}) (rational («Y» a)):=by
  let I:=Ideal.ofList xs
  let P:=rational («Y» a)
  let L:=Localization.AtPrime P
  let j:=algebraMap (Jets k n) L
  have hr:RegularMod (atMarks A «Y» I) u:=by
    apply regular_atMarks A «Y» xs [] u (by rw [List.append_nil]; exact hlen)
    rw [List.append_nil,Ideal.ofList_append,Ideal.ofList_singleton]
    exact hm
  have hmin: (atMarks A «Y» I ⊔ Ideal.span {u}).IsMinimalPrime P:=by
    refine ⟨⟨(hm a ha).isPrime,sup_le (atMarks_le A «Y» ha (le_sup_left.trans (hm a ha).le))
      (le_sup_right.trans (hm a ha).le)⟩,?_⟩
    exact fun Q hQ hQP => (hm a ha).2
      ⟨hQ.1,(sup_le_sup_right (le_atMarks A «Y» I) _).trans hQ.2⟩ hQP
  have he: (atMarks A «Y» I ⊔ Ideal.span {u}).map j = (I ⊔ Ideal.span {u}).map j:=by
    rw [Ideal.map_sup,Ideal.map_sup,atMarks_map A «Y» I ha]
  have e:cycleWeight (atMarks A «Y» I ⊔ Ideal.span {u}) P =
      cycleWeight (I ⊔ Ideal.span {u}) P:=by
    simp only [cycleWeight,dite_eq_left hmin.isPrime,cycleLength]
    rw [he]
  exact (weight_of_order V hr hmin ho).trans_eq e

def Step (V:Slices k (Jets k n)) (p:ℕ) (g:Jets k n):Prop:=
  ∀ i,∀ x ∈ V.space i,g * x ∈ V.space (i+p)

theorem cut_atMarks {x:Jets k n} {p d:ℕ}
    (hb:Upper V (atMarks A «Y» J) (d+1) B)
    (hr:RegularMod (atMarks A «Y» J) x) (hp:0 < p) (hx:Step V p x) :
    Upper V (atMarks A «Y» (J ⊔ Ideal.span {x})) d ((p:ℝ)*B):=by
  have h:=cut_upper hr hp (by decide:0 < 1)
    (fun i y hy => by rw [pow_one]; exact hx i y hy) hb
  rw [Nat.cast_one,div_one] at h
  exact h.of_le (atMarks_sup A «Y» J x)

end Points

section FiveCuts
open Proof04 (tri sat)
variable {k:Type} [Field k] {α:Type*} {A:Finset α} {«Y» :α → Fin 5 → k}
    {V:Slices k (Jets k 5)}

def inter (f g u x y:Jets k 5):=
  tri f g u ⊔ Ideal.span {x} ⊔ Ideal.span {y}

theorem list3 (f g u:Jets k 5):Ideal.ofList [f,g,u] = tri f g u:=by
  change Ideal.ofList (([f] ++ [g]) ++ [u]) = _
  rw [Ideal.ofList_append,Ideal.ofList_append,Ideal.ofList_singleton,
    Ideal.ofList_singleton,Ideal.ofList_singleton] <;> rfl

theorem list5 (f g u x y:Jets k 5) :
    Ideal.ofList ([f,g,u] ++ [x] ++ [y]) = inter f g u x y:=by
  rw [Ideal.ofList_append,Ideal.ofList_append,list3,Ideal.ofList_singleton,Ideal.ofList_singleton] <;> rfl

/-- A filtered bound for the actual five equations. Neither smoothness
of the lower divisor nor genericity of the mark is required. -/
theorem two_tests {f g u d x y:Jets k 5} {B:ℝ} {p q m:ℕ}
    (one:1 ∈ V.space 0) (hu:Upper V (sat d (tri f g u)) 2 B)
    (hp:0 < p) (hq:0 < q) (hx:Step V p x) (hy:Step V q y)
    (inj:Set.InjOn «Y» (A:Set α))
    (hd: ∀ a ∈ A,d ∉ rational («Y» a))
    (hm: ∀ a ∈ A,(inter f g u x y).IsMinimalPrime (rational («Y» a)))
    (ho: ∀ a ∈ A,u ∈ rational («Y» a) ^ m) :
    (A.card:ℝ) * m ≤ (q:ℝ) * ((p:ℝ) * B):=by
  have h₀:=hu.of_le (sat_le_atMarks A «Y» _ _ hd)
  have h₁:RegularMod (atMarks A «Y» (tri f g u)) x:=by
    rw [← list3]
    apply regular_atMarks A «Y» [f,g,u] [y] x rfl
    rw [list5]
    exact hm
  have h₂:RegularMod (atMarks A «Y» (tri f g u ⊔ Ideal.span {x})) y:=by
    have e:Ideal.ofList ([f,g,u] ++ [x]) = tri f g u ⊔ Ideal.span {x}:=by
      rw [Ideal.ofList_append,list3,Ideal.ofList_singleton]
    rw [← e]
    apply regular_atMarks A «Y» ([f,g,u] ++ [x]) [] y rfl
    rw [List.append_nil,list5]
    exact hm
  have hh:=cut_atMarks (cut_atMarks (d:=1) h₀ h₁ hp hx) h₂ hq hy (d:=0)
  refine count_points one inj hm hh ?_
  intro a ha
  have e:Ideal.ofList ([f,g,x] ++ [y]) ⊔ Ideal.span {u} = inter f g u x y:=by
    rw [Ideal.ofList_append,list3,Ideal.ofList_singleton]
    unfold inter tri
    simp only [sup_assoc,sup_comm,sup_left_comm]
  rw [← e]
  exact point_order V A «Y» ([f,g,x] ++ [y]) u rfl (by rw [e]; exact hm) ha (ho a ha)

end FiveCuts
end
end Koala6979.Solve14
