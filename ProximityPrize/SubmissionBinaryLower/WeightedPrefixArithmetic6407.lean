import ProximityPrize.SubmissionBinaryLower.ExteriorHighArithmetic6407
set_option Elab.async false

-- merged module WeightedPrefixGram6407
section Merged_WeightedPrefixGram6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407WeightedPrefix

open B6407SphericalTensor
open B6407ExteriorIncidence (indicator indicator_sum indicator_product)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

variable {I J U : Type*} [Fintype I] [Fintype J] [Fintype U] [DecidableEq I] [DecidableEq J]

private theorem centered_dot {V : Type*} [Fintype V] (x y c : V→ℝ) :
    dot (x-c) (y-c)=dot x y-dot x c-dot y c+dot c c := by
  unfold dot
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

/-- Weighted incidence Gram bound when the squared feature budget is exact.
The weights belong to the common centering vector. Pair overlap is the
ordinary unweighted overlap of the original and prefix incidences. -/
theorem count_full_weights (s : U→Finset I) (t : U→Finset J) (m : J→ℕ)
    (A G L w : ℕ) (nI : Fintype.card I=2097152)
    (budget : (∑ j,m j^2)=L) (mpos : ∀ j,1≤m j)
    (dim : 2097152+L≤2421021)
    (shell : ∀ u,A≤(s u).card ∧ (s u).card≤A+400)
    (earn : ∀ u,(∑ j,(m j:ℝ)*indicator (t u) j)=(G:ℝ)-3*((s u).card-A))
    (overlap : ∀ u v,u≠v → (s u∩s v).card+(t u∩t v).card≤w)
    (p b : ℝ) (pEq : p*2097152=A) (bEq : b*L=G) (pLarge : 3*b≤p)
    (numerator : (w:ℝ)-(p*A+b*G)≤458)
    (varianceFloor : (433500:ℝ)≤A-(p*A+b*G)-400*max 0 (2*p-6*b-1)) :
    Fintype.card U≤19124761562659934 := by
  let μ := p*(A:ℝ)+b*(G:ℝ)
  let raw (u : U) (i : I⊕J) := i.elim (indicator (s u)) (indicator (t u))
  let c (i : I⊕J) := i.elim (fun _ => p) (fun j => b*(m j:ℝ))
  let centered (u : U) : I⊕J→ℝ := raw u-c
  have sqR : (∑ j,(m j:ℝ)^2)=L := by exact_mod_cast budget
  have raw_dot (u v : U) : dot (raw u) (raw v)=((s u∩s v).card:ℝ)+(t u∩t v).card := by
    unfold dot
    rw [Fintype.sum_sum_type]
    simp only [raw,Sum.elim_inl,Sum.elim_inr,indicator_product,indicator_sum]
  have cross (u : U) : dot (raw u) c=p*(s u).card+b*((G:ℝ)-3*((s u).card-A)) := by
    unfold dot
    rw [Fintype.sum_sum_type]
    simp only [raw,c,Sum.elim_inl,Sum.elim_inr]
    have e (j : J) : indicator (t u) j*(b*(m j:ℝ))=b*((m j:ℝ)*indicator (t u) j) := by ring
    simp only [e,←Finset.mul_sum,←Finset.sum_mul,indicator_sum,earn]
    ring
  have pure : dot c c=μ := by
    unfold dot
    rw [Fintype.sum_sum_type]
    simp only [c,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nI]
    have e (j : J) : (b*(m j:ℝ))*(b*(m j:ℝ))=b^2*(m j:ℝ)^2 := by ring
    simp only [e,←Finset.mul_sum,sqR]
    unfold μ
    norm_num
    linear_combination p*pEq+b*bEq
  have formula (u v : U) :
      dot (centered u) (centered v)=
        ((s u∩s v).card:ℝ)+(t u∩t v).card-μ-
          (p-3*b)*(((s u).card-A)+((s v).card-A)) := by
    dsimp only [centered]
    rw [centered_dot,raw_dot,cross,cross,pure]
    unfold μ
    ring
  have upper (u v : U) (ne : u≠v) : dot (centered u) (centered v)≤458 := by
    rw [formula]
    have hov : ((s u∩s v).card:ℝ)+(t u∩t v).card≤w := by exact_mod_cast overlap u v ne
    have uh : (A:ℝ)≤(s u).card := by exact_mod_cast (shell u).1
    have vh : (A:ℝ)≤(s v).card := by exact_mod_cast (shell v).1
    have sub : 0≤(p-3*b)*(((s u).card-A)+((s v).card-A)) := by
      apply mul_nonneg (sub_nonneg.mpr pLarge)
      linarith
    change (w:ℝ)-μ≤458 at numerator
    linarith
  have lower (u : U) : (433500:ℝ)≤dot (centered u) (centered u) := by
    rw [formula,Finset.inter_self,Finset.inter_self]
    let a : ℝ := (s u).card
    let α : ℝ := max 0 (2*p-6*b-1)
    have al : (A:ℝ)≤a := by dsimp only [a]; exact_mod_cast (shell u).1
    have ah : a≤(A:ℝ)+400 := by dsimp only [a]; exact_mod_cast (shell u).2
    have α0 : 0≤α := le_max_left _ _
    have αv : 2*p-6*b-1≤α := le_max_right _ _
    have hpen : (2*p-6*b-1)*(a-A)≤α*400 :=
      (mul_le_mul_of_nonneg_right αv (sub_nonneg.mpr al)).trans
        (mul_le_mul_of_nonneg_left (by linarith) α0)
    have te : (0:ℝ)≤(t u).card := Nat.cast_nonneg _
    change (433500:ℝ)≤A-μ-400*α at varianceFloor
    nlinarith [hpen,te,varianceFloor]
  let norm (u : U) := Real.sqrt (dot (centered u) (centered u))
  have np (u : U) : 0<norm u := Real.sqrt_pos.2 ((by norm_num : (0:ℝ)<433500).trans_le (lower u))
  let v (u : U) (j : I⊕J) := centered u j/norm u
  have norm_dot (u z : U) :
      dot (v u) (v z)=dot (centered u) (centered z)/(norm u*norm z) := by
    simp only [dot,v,div_mul_div_comm,Finset.sum_div]
  have unit (u : U) : dot (v u) (v u)=1 := by
    rw [norm_dot,←pow_two]
    have e : (norm u)^2=dot (centered u) (centered u) :=
      Real.sq_sqrt ((by norm_num : (0:ℝ)≤433500).trans (lower u))
    rw [e]
    exact div_self (ne_of_gt ((by norm_num : (0:ℝ)<433500).trans_le (lower u)))
  have jL : Fintype.card J≤L := by
    have e : (∑ _j : J,(1:ℕ))≤∑ j,m j^2 :=
      Finset.sum_le_sum fun j _ => by
        have h := mpos j
        nlinarith
    rw [budget] at e
    simpa using e
  have d0 : 2097152≤Fintype.card (I⊕J) := by rw [Fintype.card_sum,nI]; omega
  have d1 : Fintype.card (I⊕J)≤2421021 := by rw [Fintype.card_sum,nI]; omega
  apply finiteSphere_prefix_bound v unit d0 d1
  intro u z ne
  have dp : (Fintype.card (I⊕J):ℝ)≤2421021 := by exact_mod_cast d1
  have sqrtUp : Real.sqrt (Fintype.card (I⊕J):ℝ)≤1556 := by
    have h := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (Fintype.card (I⊕J)))
    have hp := Real.sqrt_nonneg (Fintype.card (I⊕J):ℝ)
    nlinarith
  have mulLower : (433500:ℝ)≤norm u*norm z := by
    have e (v : U) : Real.sqrt (433500:ℝ)≤norm v := Real.sqrt_le_sqrt (lower v)
    have g := mul_le_mul (e u) (e z) (Real.sqrt_nonneg _) (np u).le
    rwa [←pow_two,Real.sq_sqrt (by norm_num : (0:ℝ)≤433500)] at g
  rw [norm_dot,←mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (np u) (np z))).mpr
  have h0 := mul_le_mul_of_nonneg_left (upper u z ne) (Real.sqrt_nonneg (Fintype.card (I⊕J):ℝ))
  have h1 := mul_le_mul_of_nonneg_right sqrtUp (by norm_num : (0:ℝ)≤458)
  linarith

/-- Pad the feature coordinates with unused unit weights until the total
squared centering budget is exact. Their raw incidences are all zero. -/
theorem count_padded_weights (s : U→Finset I) (t : U→Finset J) (m : J→ℕ)
    (A G L w : ℕ) (nI : Fintype.card I=2097152)
    (budget : (∑ j,m j^2)≤L) (mpos : ∀ j,1≤m j)
    (dim : 2097152+L≤2421021)
    (shell : ∀ u,A≤(s u).card ∧ (s u).card≤A+400)
    (earn : ∀ u,(∑ j,(m j:ℝ)*indicator (t u) j)=(G:ℝ)-3*((s u).card-A))
    (overlap : ∀ u v,u≠v → (s u∩s v).card+(t u∩t v).card≤w)
    (p b : ℝ) (pEq : p*2097152=A) (bEq : b*L=G) (pLarge : 3*b≤p)
    (numerator : (w:ℝ)-(p*A+b*G)≤458)
    (varianceFloor : (433500:ℝ)≤A-(p*A+b*G)-400*max 0 (2*p-6*b-1)) :
    Fintype.card U≤19124761562659934 := by
  let E := Fin (L-∑ j,m j^2)
  let t' (u : U) : Finset (J⊕E) := (t u).map Function.Embedding.inl
  let m' : J⊕E→ℕ := Sum.elim m (fun _ => 1)
  have exactBudget : (∑ j,m' j^2)=L := by
    rw [Fintype.sum_sum_type]
    simp only [m',Sum.elim_inl,Sum.elim_inr,one_pow,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Nat.cast_id,mul_one,E,Fintype.card_fin]
    omega
  have pos : ∀ j,1≤m' j := by
    rintro (j|j)
    · exact mpos j
    · exact le_rfl
  have reward (u : U) : (∑ j,(m' j:ℝ)*indicator (t' u) j)=(G:ℝ)-3*((s u).card-A) := by
    rw [Fintype.sum_sum_type]
    simp only [m',Sum.elim_inl,Sum.elim_inr,t',indicator,Finset.mem_map,Function.Embedding.inl_apply]
    simpa [indicator,mul_ite,Finset.sum_ite_mem] using earn u
  have pairs (u v : U) (ne : u≠v) :
      (s u∩s v).card+(t' u∩t' v).card≤w := by
    change (s u∩s v).card+((t u).map Function.Embedding.inl∩(t v).map Function.Embedding.inl).card≤w
    rw [←Finset.map_inter,Finset.card_map]
    exact overlap u v ne
  exact count_full_weights s t' m' A G L w nI exactBudget pos dim shell reward pairs
    p b pEq bEq pLarge numerator varianceFloor

end ProximityPrize.SubmissionBinaryLower.B6407WeightedPrefix

end Merged_WeightedPrefixGram6407

-- merged module WeightedPrefixArithmetic6407
section Merged_WeightedPrefixArithmetic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407WeightedPrefix

open B6407ExteriorIncidence (indicator)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

def gap (WF : ℕ) : ℕ := WF-5495621

def squaredBudget (WF : ℕ) : ℕ := 9*gap WF+177547

theorem native_squaredBudget (WF : ℕ) (lower : 5504993≤WF) :
    squaredBudget WF=9*WF-25*1048575+5-11*2097152 := by
  unfold squaredBudget gap
  omega

private theorem ratio_mono {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    x^2/(9*x+177547)≤y^2/(9*y+177547) := by
  have xp : 0<9*x+177547 := by linarith
  have yp : 0<9*y+177547 := by linarith
  apply (div_le_div_iff₀ xp yp).mpr
  have s1 : 0≤(y-x)*(9*x*y+177547*(x+y)) := by
    apply mul_nonneg (sub_nonneg.mpr hxy)
    have hy : 0≤y := hx.trans hxy
    positivity
  calc
    _ ≤ x^2*(9*y+177547)+(y-x)*(9*x*y+177547*(x+y)) := le_add_of_nonneg_right s1
    _ = _ := by ring

private theorem gap_bounds (WF : ℕ) (lower : 5504993≤WF) (upper : WF≤5511879) :
    9372≤gap WF ∧ gap WF≤16258 ∧ 261895≤squaredBudget WF ∧
      2097152+squaredBudget WF≤2421021 := by
  unfold squaredBudget gap
  omega

private theorem mean_weight_bounds (WF : ℕ) (lower : 5504993≤WF) (upper : WF≤5511879) :
    let p : ℝ := 1482349/2097152
    let b : ℝ := (gap WF:ℝ)/squaredBudget WF
    p*2097152=1482349 ∧ b*squaredBudget WF=gap WF ∧ 3*b≤p ∧
    (1048575:ℝ)-(p*1482349+b*gap WF)≤458 ∧
    (433500:ℝ)≤1482349-(p*1482349+b*gap WF)-400*max 0 (2*p-6*b-1) := by
  let p : ℝ := 1482349/2097152
  let g : ℝ := gap WF
  let L : ℝ := squaredBudget WF
  let b := g/L
  obtain ⟨gl,gh,Llo,_⟩ := gap_bounds WF lower upper
  have g0 : 0≤g := Nat.cast_nonneg _
  have sl : (9372:ℝ)≤g := by dsimp only [g]; exact_mod_cast gl
  have sh : g≤16258 := by dsimp only [g]; exact_mod_cast gh
  have eq : L=9*g+177547 := by
    change ((9*gap WF+177547:ℕ):ℝ)=9*(gap WF:ℝ)+177547
    push_cast
    rfl
  have Lpos : 0<L := by linarith
  have bp : 0≤b := div_nonneg g0 Lpos.le
  have lo : (335:ℝ)≤b*g := by
    have h := ratio_mono (by norm_num : (0:ℝ)≤9372) sl
    have e : b*g=g^2/(9*g+177547) := by unfold b; rw [eq]; ring
    rw [e]
    exact (by norm_num : (335:ℝ)≤9372^2/(9*9372+177547)).trans h
  have hi : b*g≤817 := by
    have h := ratio_mono g0 sh
    have e : b*g=g^2/(9*g+177547) := by unfold b; rw [eq]; ring
    rw [e]
    exact h.trans (by norm_num)
  have bu : b≤(1:ℝ)/16 := by
    apply (div_le_iff₀ Lpos).mpr
    linarith
  have pp : 2*p-1≥0 := by norm_num [p]
  have v : max 0 (2*p-6*b-1)≤2*p-1 := max_le pp (by linarith)
  refine ⟨by norm_num [p],div_mul_cancel₀ _ (ne_of_gt Lpos),?_,?_,?_⟩
  · change 3*b≤p
    norm_num [p]
    linarith
  · change (1048575:ℝ)-(p*1482349+b*g)≤458
    norm_num [p]
    linarith
  · change (433500:ℝ)≤1482349-(p*1482349+b*g)-400*max 0 (2*p-6*b-1)
    have numeric : (433500:ℝ)≤1482349-(p*1482349+817)-400*(2*p-1) := by norm_num [p]
    have portion : (1482349:ℝ)-(p*1482349+817)≤1482349-(p*1482349+b*g) := by
      linarith only [hi]
    have tax : (400:ℝ)*max 0 (2*p-6*b-1)≤400*(2*p-1) :=
      mul_le_mul_of_nonneg_left v (by norm_num)
    exact numeric.trans (sub_le_sub portion tax)

/-- Abstract shared-prefix count throughout the uniform lower scalar shell.
The hypotheses about coordinates, weights and earned fit multiplicities
are the interface to the separate prefix-tree construction. -/
theorem uniform_prefix_count {I J U : Type*} [Fintype I] [Fintype J] [Fintype U]
    [DecidableEq I] [DecidableEq J]
    (s : U→Finset I) (t : U→Finset J) (m : J→ℕ) (WF : ℕ)
    (lower : 5504993≤WF) (upper : WF≤5511879) (nI : Fintype.card I=2097152)
    (weights : (∑ j,m j^2)≤squaredBudget WF) (mpos : ∀ j,1≤m j)
    (shell : ∀ u,1482349≤(s u).card ∧ (s u).card≤1482749)
    (earn : ∀ u,(∑ j,(m j:ℝ)*indicator (t u) j)=((WF-1048575+1:ℕ):ℝ)-3*(s u).card)
    (overlap : ∀ u v,u≠v → (s u∩s v).card+(t u∩t v).card≤1048575) :
    Fintype.card U≤19124761562659934 := by
  have dims := (gap_bounds WF lower upper).2.2.2
  obtain ⟨peq,beq,pLarge,num,variance⟩ := mean_weight_bounds WF lower upper
  have height : WF-1048575+1=gap WF+3*1482349 := by unfold gap; omega
  apply count_padded_weights s t m 1482349 (gap WF) (squaredBudget WF) 1048575
    nI weights mpos dims shell _ overlap _ _ peq beq pLarge num variance
  intro u
  rw [earn u,height]
  push_cast
  ring

section Native

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HardScalarResidual (fits)
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem native_prefix_count {J : Type*} [Fintype J] [DecidableEq J]
    (u : I→K) (S : Finset (K[X])) (WF : ℕ) (lower : 5504993≤WF) (upper : WF≤5511879)
    (prefixFits : S→Finset J) (weight : J→ℕ) (wpos : ∀ j,1≤weight j)
    (budget : (∑ j,weight j^2)≤squaredBudget WF)
    (shell : ∀ P : S,1482349≤(fits u P.val).card ∧ (fits u P.val).card≤1482749)
    (reward : ∀ P : S,(∑ j,(weight j:ℝ)*indicator (prefixFits P) j)=
      ((WF-1048575+1:ℕ):ℝ)-3*(fits u P.val).card)
    (pair : ∀ P Q : S,P≠Q →
      (fits u P.val∩fits u Q.val).card+(prefixFits P∩prefixFits Q).card≤1048575) :
    S.card≤19124761562659934 := by
  have h := uniform_prefix_count (fun P : S => fits u P.val) prefixFits weight WF lower upper
    BinaryLargeGap.index_card budget wpos shell reward pair
  simpa only [Fintype.card_coe] using h

end Native

end ProximityPrize.SubmissionBinaryLower.B6407WeightedPrefix

end Merged_WeightedPrefixArithmetic6407
