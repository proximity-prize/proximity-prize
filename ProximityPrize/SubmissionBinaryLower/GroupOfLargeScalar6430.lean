import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part0
set_option Elab.async false
set_option linter.all false
section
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
local notation (priority:=high) "X" => Polynomial.X
private lemma uq6{u:I->K}{a:ContactPoly K}
  (f:Model u (fun _=>0) 1)(d:f.F=cLiftZ a):
  mixed 1 f.F<=5:=by
 have zero:wYZ 0 f.F=0:=by rw[d];exact uu5.u36 a
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree<=0:=
  unG zero.le
 rw[ujW]
 intro k j i c
 have l:f.F.coeff k≠0:=fun e=>c (by simp[e])
 have o:k<=1:=(Polynomial.le_natDegree_of_ne_zero l).trans f.slope.le
 have b:(f.F.coeff k).coeff j≠0:=fun e=>c (by simp[e])
 have n:j<=5:=(Polynomial.le_natDegree_of_ne_zero b).trans (f.degree k)
 have g:=coeff k j i
 have m:k=1->j<=4:=by
  intro h;subst h
  exact(Polynomial.le_natDegree_of_ne_zero b).trans f.quartic.le
 rcases(show k=0\/k=1 by omega) with rfl | rfl
 ·omega
 ·have:=m rfl;omega
private lemma u2v{u:I->K}{a:ContactPoly K}(f:Model u (fun _=>0) 1)
  (c:f.F=cLiftZ a)(i:I)(h3:f.k i=3)
  (P:K[X])(h:evalContact a P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have j:exceptional f i:=uqz f i h3
 have l:leading f i≠0:=leading_ne f i j
 have e:(leading f i).natDegree<=106*1:=
  usK f ((uq6 f c).trans (by decide)) i
 have n:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans e)).trans_lt (by norm_num)
 obtain⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra b;push Not at b
  have:=Finset.card_le_card (show (Finset.univ:Finset K)⊆(leading f i).roots.toFinset from fun x _=>b x)
  rw[Finset.card_univ] at this;omega
 have d:(leading f i).eval z≠0:=fun m=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots l).mpr m))
 have g:evalContact (ubu f.F z) P=0:=by rw[c,umT];exact h
 simpa using ura f i h3 z d P g
lemma uzN{u:I->K}{g:ContactPoly K}
  (f:Model u (fun _=>0) 1)(c:f.F=cLiftZ g)
  (o:5242874<=f.WF)(q:f.WF<5872020)
  (charge:uc1.charge f<299640)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree<=wY)
  (j: ∀ P∈S,A<=(fits u P).card)
  (roots: ∀ P∈S,evalContact g P=0)
  (r:5242874<=f.WF)(s:ul9.shortBand f.WF f.k)
  (l: ∀ P∈S,86001<=G_val f.WF f.k (fits u P)):
  S.card<=16899:=by
 by_cases a:S.Nonempty
 ·obtain⟨P₀,hP₀⟩:=a
  have b (P:K[X])(hP:P∈S)(i:I)(h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f c i h P (roots P hP)⟩
  have d:=u2k f.WF o f.k (uo3 f) (fits u P₀) (j P₀ hP₀)
   (b P₀ hP₀) (l P₀ hP₀)
  obtain⟨Q,E,cert⟩:=capture (Or.inl rfl) f o q r s
   ((uq6 f c).trans (by decide)) charge d
  have e (z:K)(hz:z ∉ E)(P:K[X])(hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have n:evalContact (ubu f.F z) P=0:=by
    rw[c,umT]
    exact roots P hP
   exact cert.roots z hz P (fits u P) (deg P hP) n
    (fun i=>by rw[udz];simp[fits]) (j P hP) (b P hP) (l P hP)
  have m:E.card+41843256*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have p:=cert.exceptions
   norm_num at p ⊢
   omega
  exact(uzo.count Q cert.nonzero _ cert.seed E m S e).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp a,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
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
local notation (priority:=high) "X" => Polynomial.X
private lemma uq6{u:I->K}{a:ContactPoly K}
  (f:Model u (fun _=>0) 1)(d:f.F=cLiftZ a):
  mixed 1 f.F<=5:=by
 have zero:wYZ 0 f.F=0:=by rw[d];exact uu5.u36 a
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree<=0:=
  unG zero.le
 rw[ujW]
 intro k j i c
 have l:f.F.coeff k≠0:=fun e=>c (by simp[e])
 have o:k<=1:=(Polynomial.le_natDegree_of_ne_zero l).trans f.slope.le
 have b:(f.F.coeff k).coeff j≠0:=fun e=>c (by simp[e])
 have n:j<=5:=(Polynomial.le_natDegree_of_ne_zero b).trans (f.degree k)
 have g:=coeff k j i
 have m:k=1->j<=4:=by
  intro h;subst h
  exact(Polynomial.le_natDegree_of_ne_zero b).trans f.quartic.le
 rcases(show k=0\/k=1 by omega) with rfl | rfl
 ·omega
 ·have:=m rfl;omega
private lemma u2v{u:I->K}{a:ContactPoly K}(f:Model u (fun _=>0) 1)
  (c:f.F=cLiftZ a)(i:I)(h3:f.k i=3)
  (P:K[X])(h:evalContact a P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have j:exceptional f i:=uqz f i h3
 have l:leading f i≠0:=leading_ne f i j
 have e:(leading f i).natDegree<=106*1:=
  usK f ((uq6 f c).trans (by decide)) i
 have n:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans e)).trans_lt (by norm_num)
 obtain⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra b;push Not at b
  have:=Finset.card_le_card (show (Finset.univ:Finset K)⊆(leading f i).roots.toFinset from fun x _=>b x)
  rw[Finset.card_univ] at this;omega
 have d:(leading f i).eval z≠0:=fun m=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots l).mpr m))
 have g:evalContact (ubu f.F z) P=0:=by rw[c,umT];exact h
 simpa using ura f i h3 z d P g
lemma uzN{u:I->K}{g:ContactPoly K}
  (f:Model u (fun _=>0) 1)(c:f.F=cLiftZ g)
  (o:5242874<=f.WF)(p:f.WF<5872020)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree<=wY)
  (j: ∀ P∈S,A<=(fits u P).card)
  (roots: ∀ P∈S,evalContact g P=0)
  (q:5242874<=f.WF)(r:f.WF<5570674)
  (l: ∀ P∈S,96101<=G_val f.WF f.k (fits u P)):
  S.card<=15980:=by
 by_cases a:S.Nonempty
 ·obtain⟨P₀,hP₀⟩:=a
  have b (P:K[X])(hP:P∈S)(i:I)(h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f c i h P (roots P hP)⟩
  have d:=u2k f.WF o f.k (uo3 f) (fits u P₀) (j P₀ hP₀)
   (b P₀ hP₀) (l P₀ hP₀)
  obtain⟨Q,cert⟩:=capture (Or.inl rfl) f o p q r
   ((uq6 f c).trans (by decide)) d
  have e (z:K)(_:z ∉ (∅ :Finset K))(P:K[X])(hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have n:evalContact (ubu f.F z) P=0:=by
    rw[c,umT]
    exact roots P hP
   exact cert.roots z P (fits u P) (deg P hP) n
    (fun i=>by rw[udz];simp[fits]) (j P hP) (b P hP) (l P hP)
  have m:(∅ :Finset K).card+28247882*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact(uzo.count Q cert.nonzero _ cert.seed ∅ m S e).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp a,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.uwQ
end
set_option autoImplicit false
section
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
local notation (priority:=high) "X" => Polynomial.X
private lemma uq6{u:I->K}{a:ContactPoly K}
  (f:Model u (fun _=>0) 1)(d:f.F=cLiftZ a):
  mixed 1 f.F<=5:=by
 have zero:wYZ 0 f.F=0:=by rw[d];exact uu5.u36 a
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree<=0:=
  unG zero.le
 rw[ujW]
 intro k j i c
 have l:f.F.coeff k≠0:=fun e=>c (by simp[e])
 have o:k<=1:=(Polynomial.le_natDegree_of_ne_zero l).trans f.slope.le
 have b:(f.F.coeff k).coeff j≠0:=fun e=>c (by simp[e])
 have n:j<=5:=(Polynomial.le_natDegree_of_ne_zero b).trans (f.degree k)
 have g:=coeff k j i
 have m:k=1->j<=4:=by
  intro h;subst h
  exact(Polynomial.le_natDegree_of_ne_zero b).trans f.quartic.le
 rcases(show k=0\/k=1 by omega) with rfl | rfl
 ·omega
 ·have:=m rfl;omega
private lemma u2v{u:I->K}{a:ContactPoly K}(f:Model u (fun _=>0) 1)
  (c:f.F=cLiftZ a)(i:I)(h3:f.k i=3)
  (P:K[X])(h:evalContact a P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have j:exceptional f i:=uqz f i h3
 have l:leading f i≠0:=leading_ne f i j
 have e:(leading f i).natDegree<=106*1:=
  usK f ((uq6 f c).trans (by decide)) i
 have n:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans e)).trans_lt (by norm_num)
 obtain⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra b;push Not at b
  have:=Finset.card_le_card (show (Finset.univ:Finset K)⊆(leading f i).roots.toFinset from fun x _=>b x)
  rw[Finset.card_univ] at this;omega
 have d:(leading f i).eval z≠0:=fun m=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots l).mpr m))
 have g:evalContact (ubu f.F z) P=0:=by rw[c,umT];exact h
 simpa using ura f i h3 z d P g
lemma uzN{u:I->K}{g:ContactPoly K}
  (f:Model u (fun _=>0) 1)(c:f.F=cLiftZ g)
  (o:5242874<=f.WF)(p:f.WF<5872020)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree<=wY)
  (j: ∀ P∈S,A<=(fits u P).card)
  (roots: ∀ P∈S,evalContact g P=0)
  (q:5570674<=f.WF)(r:f.WF<5671794)
  (l: ∀ P∈S,96101<=G_val f.WF f.k (fits u P)):
  S.card<=13123:=by
 by_cases a:S.Nonempty
 ·obtain⟨P₀,hP₀⟩:=a
  have b (P:K[X])(hP:P∈S)(i:I)(h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f c i h P (roots P hP)⟩
  have d:=u2k f.WF o f.k (uo3 f) (fits u P₀) (j P₀ hP₀)
   (b P₀ hP₀) (l P₀ hP₀)
  obtain⟨Q,cert⟩:=capture (Or.inl rfl) f o p q r
   ((uq6 f c).trans (by decide)) d
  have e (z:K)(_:z ∉ (∅ :Finset K))(P:K[X])(hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have n:evalContact (ubu f.F z) P=0:=by
    rw[c,umT]
    exact roots P hP
   exact cert.roots z P (fits u P) (deg P hP) n
    (fun i=>by rw[udz];simp[fits]) (j P hP) (b P hP) (l P hP)
  have m:(∅ :Finset K).card+25601294*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact(uzo.count Q cert.nonzero _ cert.seed ∅ m S e).trans (cert.degree.trans (by decide))
 ·rw[Finset.not_nonempty_iff_eq_empty.mp a,Finset.card_empty]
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
local notation (priority:=high) "X" => Polynomial.X
lemma uzN{u:I->K}{d:ContactPoly K}
  (f:Model u (fun _=>0) 1)(b:f.F=cLiftZ d)
  (h:5242874<=f.WF)(j:f.WF<5872020)
  (charge:uc1.charge f<299640)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree<=wY)
  (c: ∀ P∈S,A<=(fits u P).card)
  (a: ∀ P∈S,evalContact d P=0)
  (l:f.WF<5671794)
  (e: ∀ P∈S,(if ul9.shortBand f.WF f.k then 86001 else 96101)<=G_val f.WF f.k (fits u P)):
  S.card<=16899:=by
 by_cases g:ul9.shortBand f.WF f.k
 ·exact(ul9.uzN f b h j charge S deg c a h g (by simpa only[if_pos g] using e)).trans (by decide)
 by_cases m:f.WF<5570674
 ·exact(uwQ.uzN f b h j S deg c a (by omega) (by omega) (by simpa only[if_neg g] using e)).trans (by decide)
 exact(u53.uzN f b h j S deg c a (by omega) (by omega) (by simpa only[if_neg g] using e)).trans (by decide)
