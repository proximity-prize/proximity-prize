import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part0
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ AtI umT)
open ubx (A udz)
open uu6 (AGy)
open ueK (yY uqz leading B4r usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I->K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP):
  UT 1 f.F<=5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 AFP
 have coeff:∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree<=0:=
  unG zero.le
 rw[ujW]
 intro k j i UA
 have hkj:f.F.coeff k≠0:=fun h0=>UA (by simp[h0])
 have hk:k<=1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=>UA (by simp[h0])
 have hj:j<=5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have DQS:=coeff k j i
 have h4:k=1->j<=4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.Uu.le
 rcases (show k=0\/k=1 by omega) with rfl | rfl
 .omega
 .have:=h4 rfl;omega
private theorem u2v {u:I->K} {AFP:Wa K} (f:Model u (fun _=>0) 1)
  (lift:f.F=AtI AFP) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:ABm AFP P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:yY f i:=uqz f i h3
 have UA:leading f i≠0:=B4r f i hex
 have AOH:(leading f i).natDegree<=106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans AOH)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩:∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra A3f;push Not at A3f
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=>A3f x)
  rw[Finset.card_univ] at this;omega
 have EZu:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots UA).mpr h0))
 have Amv:ABm (ZG f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z EZu P Amv
theorem uzN {u:I->K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<289413)
  (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree<=wY)
  (many:∀ P∈S,A<=(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (hl:5242874<=f.WF) (hu:ul9.Cw6 f.WF f.k)
  (O1:∀ P∈S,82995<=VJ f.WF f.k (AGy u P)):
  S.card<=16899:=by
 by_cases nonempty:S.Nonempty
 .obtain ⟨lN,CMe⟩:=nonempty
  have ACC (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈AGy u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  have Ask:=u2k f.WF lo f.k (uo3 f) (AGy u lN) (many lN CMe)
   (ACC lN CMe) (O1 lN CMe)
  obtain ⟨Q,E,cert⟩:=Bx1 (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) charge Ask
  have Adi (z:K) (hz:z ∉ E) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:ABm (ZG f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z hz P (AGy u P) (deg P hP) onF
    (fun i=>by rw[udz];simp[AGy]) (many P hP) (ACC P hP) (O1 P hP)
  have vK:E.card+35260136*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have he:=cert.BO0
   norm_num at he ⊢
   omega
  exact (uzo.count Q cert.nonzero _ cert.AAq E vK S Adi).trans cert.degree
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ AtI umT)
open ubx (A udz)
open uu6 (AGy)
open ueK (yY uqz leading B4r usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I->K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP):
  UT 1 f.F<=5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 AFP
 have coeff:∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree<=0:=
  unG zero.le
 rw[ujW]
 intro k j i UA
 have hkj:f.F.coeff k≠0:=fun h0=>UA (by simp[h0])
 have hk:k<=1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=>UA (by simp[h0])
 have hj:j<=5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have DQS:=coeff k j i
 have h4:k=1->j<=4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.Uu.le
 rcases (show k=0\/k=1 by omega) with rfl | rfl
 .omega
 .have:=h4 rfl;omega
private theorem u2v {u:I->K} {AFP:Wa K} (f:Model u (fun _=>0) 1)
  (lift:f.F=AtI AFP) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:ABm AFP P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:yY f i:=uqz f i h3
 have UA:leading f i≠0:=B4r f i hex
 have AOH:(leading f i).natDegree<=106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans AOH)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩:∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra A3f;push Not at A3f
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=>A3f x)
  rw[Finset.card_univ] at this;omega
 have EZu:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots UA).mpr h0))
 have Amv:ABm (ZG f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z EZu P Amv
theorem uzN {u:I->K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree<=wY)
  (many:∀ P∈S,A<=(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (hl:5242874<=f.WF) (hu:f.WF<5569984)
  (O1:∀ P∈S,92900<=VJ f.WF f.k (AGy u P)):
  S.card<=15980:=by
 by_cases nonempty:S.Nonempty
 .obtain ⟨lN,CMe⟩:=nonempty
  have ACC (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈AGy u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  have Ask:=u2k f.WF lo f.k (uo3 f) (AGy u lN) (many lN CMe)
   (ACC lN CMe) (O1 lN CMe)
  obtain ⟨Q,cert⟩:=Bx1 (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) Ask
  have Adi (z:K) (_:z ∉ (∅:Finset K)) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:ABm (ZG f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z P (AGy u P) (deg P hP) onF
    (fun i=>by rw[udz];simp[AGy]) (many P hP) (ACC P hP) (O1 P hP)
  have vK:(∅:Finset K).card+23309421*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact (uzo.count Q cert.nonzero _ cert.AAq ∅ vK S Adi).trans cert.degree
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.uwQ
end
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.u53
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ AtI umT)
open ubx (A udz)
open uu6 (AGy)
open ueK (yY uqz leading B4r usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I->K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP):
  UT 1 f.F<=5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 AFP
 have coeff:∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree<=0:=
  unG zero.le
 rw[ujW]
 intro k j i UA
 have hkj:f.F.coeff k≠0:=fun h0=>UA (by simp[h0])
 have hk:k<=1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=>UA (by simp[h0])
 have hj:j<=5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have DQS:=coeff k j i
 have h4:k=1->j<=4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.Uu.le
 rcases (show k=0\/k=1 by omega) with rfl | rfl
 .omega
 .have:=h4 rfl;omega
private theorem u2v {u:I->K} {AFP:Wa K} (f:Model u (fun _=>0) 1)
  (lift:f.F=AtI AFP) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:ABm AFP P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:yY f i:=uqz f i h3
 have UA:leading f i≠0:=B4r f i hex
 have AOH:(leading f i).natDegree<=106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans AOH)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩:∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra A3f;push Not at A3f
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=>A3f x)
  rw[Finset.card_univ] at this;omega
 have EZu:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots UA).mpr h0))
 have Amv:ABm (ZG f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z EZu P Amv
theorem uzN {u:I->K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree<=wY)
  (many:∀ P∈S,A<=(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (hl:5569984<=f.WF) (hu:f.WF<5872020)
  (O1:∀ P∈S,92900<=VJ f.WF f.k (AGy u P)):
  S.card<=13123:=by
 by_cases nonempty:S.Nonempty
 .obtain ⟨lN,CMe⟩:=nonempty
  have ACC (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈AGy u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  have Ask:=u2k f.WF lo f.k (uo3 f) (AGy u lN) (many lN CMe)
   (ACC lN CMe) (O1 lN CMe)
  obtain ⟨Q,cert⟩:=Bx1 (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) Ask
  have Adi (z:K) (_:z ∉ (∅:Finset K)) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:ABm (ZG f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z P (AGy u P) (deg P hP) onF
    (fun i=>by rw[udz];simp[AGy]) (many P hP) (ACC P hP) (O1 P hP)
  have vK:(∅:Finset K).card+20931135*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact (uzo.count Q cert.nonzero _ cert.AAq ∅ vK S Adi).trans (cert.degree.trans (by decide))
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.u53
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ AtI umT)
open ubx (A udz)
open uu6 (AGy)
open ueK (yY uqz leading B4r usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem uzN {u:I->K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<289413)
  (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree<=wY)
  (many:∀ P∈S,A<=(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (O1:∀ P∈S,(if ul9.Cw6 f.WF f.k then 82995 else 92900)<=VJ f.WF f.k (AGy u P)):
  S.card<=16899:=by
 by_cases h0:ul9.Cw6 f.WF f.k
 .exact (ul9.uzN f lift lo hi charge S deg many roots lo h0 (by simpa only [if_pos h0] using O1)).trans (by decide)
 by_cases h1:f.WF<5569984
 .exact (uwQ.uzN f lift lo hi S deg many roots (by omega) (by omega) (by simpa only [if_neg h0] using O1)).trans (by decide)
 exact (u53.uzN f lift lo hi S deg many roots (by omega) (by omega) (by simpa only [if_neg h0] using O1)).trans (by decide)
