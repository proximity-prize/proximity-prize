import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part0
set_option Elab.async false
set_option linter.all false
section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.ul9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val cLiftZ umT)
open ubx (A udz)
open uu6 (fits)
open ueK (exceptional uqz leading leading_ne usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  unG zero.le
 rw[ujW]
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
private theorem u2v {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=uqz f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (ubu f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z hsafe P hvan
theorem uzN {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<275571)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5242874≤ f.WF) (hu:ul9.shortBand f.WF f.k)
  (gap: ∀ P∈S,80501≤ G_val f.WF f.k (fits u P)):
  S.card≤16899:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  have profile:=u2k f.WF lo f.k (uo3 f) (fits u P₀) (many P₀ hP₀)
   (forced P₀ hP₀) (gap P₀ hP₀)
  obtain ⟨Q,E,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) charge profile
  have vanish (z:K) (hz:z ∉ E) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (ubu f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z hz P (fits u P) (deg P hP) onF
    (fun i=> by rw[udz];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:E.card+36377422*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have he:=cert.exceptions
   norm_num at he ⊢
   omega
  exact (uzo.count Q cert.nonzero _ cert.seed E room S vanish).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val cLiftZ umT)
open ubx (A udz)
open uu6 (fits)
open ueK (exceptional uqz leading leading_ne usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  unG zero.le
 rw[ujW]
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
private theorem u2v {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=uqz f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (ubu f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z hsafe P hvan
theorem uzN {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5242874≤ f.WF) (hu:f.WF<5568674)
  (gap: ∀ P∈S,89001≤ G_val f.WF f.k (fits u P)):
  S.card≤15980:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  have profile:=u2k f.WF lo f.k (uo3 f) (fits u P₀) (many P₀ hP₀)
   (forced P₀ hP₀) (gap P₀ hP₀)
  obtain ⟨Q,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) profile
  have vanish (z:K) (_:z ∉ (∅ :Finset K)) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (ubu f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z P (fits u P) (deg P hP) onF
    (fun i=> by rw[udz];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:(∅ :Finset K).card+23730285*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact (uzo.count Q cert.nonzero _ cert.seed ∅ room S vanish).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.uwQ
end
set_option autoImplicit false
section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.u53
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val cLiftZ umT)
open ubx (A udz)
open uu6 (fits)
open ueK (exceptional uqz leading leading_ne usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  unG zero.le
 rw[ujW]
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
private theorem u2v {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=uqz f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (ubu f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z hsafe P hvan
theorem uzN {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5568674≤ f.WF) (hu:f.WF<5872020)
  (gap: ∀ P∈S,89001≤ G_val f.WF f.k (fits u P)):
  S.card≤13123:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  have profile:=u2k f.WF lo f.k (uo3 f) (fits u P₀) (many P₀ hP₀)
   (forced P₀ hP₀) (gap P₀ hP₀)
  obtain ⟨Q,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) profile
  have vanish (z:K) (_:z ∉ (∅ :Finset K)) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (ubu f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z P (fits u P) (deg P hP) onF
    (fun i=> by rw[udz];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:(∅ :Finset K).card+21052617*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact (uzo.count Q cert.nonzero _ cert.seed ∅ room S vanish).trans (cert.degree.trans (by decide))
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.u53
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val cLiftZ umT)
open ubx (A udz)
open uu6 (fits)
open ueK (exceptional uqz leading leading_ne usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem uzN {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<275571)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (gap: ∀ P∈S,(if ul9.shortBand f.WF f.k then 80501 else 89001)≤ G_val f.WF f.k (fits u P)):
  S.card≤16899:=by
 by_cases h0:ul9.shortBand f.WF f.k
 ·exact (ul9.uzN f lift lo hi charge S deg many roots lo h0 (by simpa only [if_pos h0] using gap)).trans (by decide)
 by_cases h1:f.WF<5568674
 ·exact (uwQ.uzN f lift lo hi S deg many roots (by omega) (by omega) (by simpa only [if_neg h0] using gap)).trans (by decide)
 exact (u53.uzN f lift lo hi S deg many roots (by omega) (by omega) (by simpa only [if_neg h0] using gap)).trans (by decide)
