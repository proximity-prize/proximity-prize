import ProximityPrize.SubmissionBinaryLower.GroupOfLarge1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfUltra0X42Labels6430


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Large
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (narrow43:f.WF-5242874+4*BLarge0X42.orderCount f.k 0+2*BLarge0X42.orderCount f.k 1<429000)
  (gap: ∀ z∈S,(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501)≤ G_val f.WF f.k (Az z)):
  S.card≤481000000000000000*q:=by
 by_cases h0:BLarge0X42.shortBand f.WF f.k
 ·exact BLarge0X42.labels hq f lo hi height charge S P Az native bad lo h0 narrow43 (by simpa only [if_pos h0] using gap)
 by_cases h1:f.WF<5560874
 ·exact BLarge1X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
 exact BLarge2X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
end ProximityPrize.SubmissionBinaryLower.B6430Large
section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem scalar_mixed_le_five {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact B6402ScalarLift.constant_height F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  natDegree_Z_le_of_wYZ zero.le
 rw[mixed_le_iff]
 intro k j i hne
 have hkj:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem scalar_order_three_fits {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=order_three_exceptional f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  leading_seed_cap f ((scalar_mixed_le_five f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (evalZContact f.F z) P=0:=by rw[lift,evalZContact_cLiftZ];exact root
 simpa using order_three_fits f i h3 z hsafe P hvan
theorem scalar_card_le_ordinate {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (charge:B6407LabelAlphabet.charge f<237600) (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5242874≤ f.WF) (hu:f.WF<5872020)
  (profile:449300+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ P∈S,((53500-((min 8300 (3*((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-449300)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)-(((fits u P).card-1477860:ℕ):ℤ)≤ G_val f.WF f.k (fits u P)):
  S.card≤5308:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,scalar_order_three_fits f lift i h P (roots P hP)⟩
  have cap3:orderCount f.k 3≤79200:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<237600 at charge
   omega
  obtain ⟨Q,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((scalar_mixed_le_five f lift).trans (by decide)) cap3 profile
  have vanish (z:K) (_:z ∉ (∅ :Finset K)) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (evalZContact f.F z) P=0:=by
    rw[lift,evalZContact_cLiftZ]
    exact roots P hP
   exact cert.roots z P (fits u P) (deg P hP) onF
    (fun i=> by rw[eval_linePow];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:(∅ :Finset K).card+8717136*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact (B6402ScalarEquation.count Q cert.nonzero _ cert.seed ∅ room S vanish).trans (cert.degree.trans (by decide))
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end
section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra1X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem scalar_mixed_le_five {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact B6402ScalarLift.constant_height F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  natDegree_Z_le_of_wYZ zero.le
 rw[mixed_le_iff]
 intro k j i hne
 have hkj:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem scalar_order_three_fits {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=order_three_exceptional f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  leading_seed_cap f ((scalar_mixed_le_five f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (evalZContact f.F z) P=0:=by rw[lift,evalZContact_cLiftZ];exact root
 simpa using order_three_fits f i h3 z hsafe P hvan
theorem scalar_card_le_ordinate {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤f.WF) (hi:f.WF<5872020)
  (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (low:orderCount f.k 0+orderCount f.k 1≤350000)
  (profile:429000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ P∈S,((57000-((min 3500 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-429000)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)-(((fits u P).card-1477860:ℕ):ℤ)≤G_val f.WF f.k (fits u P)):
  S.card≤5328:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,scalar_order_three_fits f lift i h P (roots P hP)⟩
  obtain ⟨Q,E,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((scalar_mixed_le_five f lift).trans (by decide)) charge low profile
  have vanish (z:K) (hz:z ∉ E) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (evalZContact f.F z) P=0:=by
    rw[lift,evalZContact_cLiftZ]
    exact roots P hP
   exact cert.roots z hz P (fits u P) (deg P hP) onF
    (fun i=> by rw[eval_linePow];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:E.card+8517094*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have he:=cert.exceptions
   norm_num at he ⊢
   omega
  exact (B6402ScalarEquation.count Q cert.nonzero _ cert.seed E room S vanish).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.BUltra1X42
end
section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem scalar_mixed_le_five {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact B6402ScalarLift.constant_height F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  natDegree_Z_le_of_wYZ zero.le
 rw[mixed_le_iff]
 intro k j i hne
 have hkj:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem scalar_order_three_fits {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=order_three_exceptional f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  leading_seed_cap f ((scalar_mixed_le_five f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (evalZContact f.F z) P=0:=by rw[lift,evalZContact_cLiftZ];exact root
 simpa using order_three_fits f i h3 z hsafe P hvan
theorem scalar_card_le_ordinate {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5242874≤ f.WF) (hu:BLarge0X42.shortBand f.WF f.k)
  (gap: ∀ P∈S,72501≤ G_val f.WF f.k (fits u P)):
  S.card≤12890:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,scalar_order_three_fits f lift i h P (roots P hP)⟩
  have profile:=profile_room f.WF lo f.k (model_order_cap f) (fits u P₀) (many P₀ hP₀)
   (forced P₀ hP₀) (gap P₀ hP₀)
  obtain ⟨Q,E,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((scalar_mixed_le_five f lift).trans (by decide)) charge profile
  have vanish (z:K) (hz:z ∉ E) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (evalZContact f.F z) P=0:=by
    rw[lift,evalZContact_cLiftZ]
    exact roots P hP
   exact cert.roots z hz P (fits u P) (deg P hP) onF
    (fun i=> by rw[eval_linePow];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:E.card+119055524*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have he:=cert.exceptions
   norm_num at he ⊢
   omega
  exact (B6402ScalarEquation.count Q cert.nonzero _ cert.seed E room S vanish).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Large
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem scalar_card_le_ordinate {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (gap: ∀ P∈S,(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501)≤ G_val f.WF f.k (fits u P)):
  S.card≤16000:=by
 by_cases h0:BLarge0X42.shortBand f.WF f.k
 ·exact (BLarge0X42.scalar_card_le_ordinate f lift lo hi charge S deg many roots lo h0 (by simpa only [if_pos h0] using gap)).trans (by decide)
 by_cases h1:f.WF<5560874
 ·exact (BLarge1X42.scalar_card_le_ordinate f lift lo hi S deg many roots (by omega) (by omega) (by simpa only [if_neg h0] using gap)).trans (by decide)
 exact (BLarge2X42.scalar_card_le_ordinate f lift lo hi S deg many roots (by omega) (by omega) (by simpa only [if_neg h0] using gap)).trans (by decide)
