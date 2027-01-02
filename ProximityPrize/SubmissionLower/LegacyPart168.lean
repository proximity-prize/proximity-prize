-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart167
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRo.dRq
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open kbE (Parameter kbC Seed kbN Exponent kgn genericPoint liftAt residue)
open kbF (kbA kb6 keQ keS keR fyV kcC kdv kcP kcD kdz kdx other_invol kgz kgo kfU kfV)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open scoped Polynomial BigOperators
def fuC{h:ℕ}{D:dZ0 h}(i:Fin 2)(Crt:dZR D):Polynomial SeedField:=
 (kfW i (Crt.denominator i))⁻¹•(Crt.abE i).map (kfW i)
def mvq{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g:ℕ):Submodule L dZ1 where
 carrier:={P | ∀r≤g,
  (MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):fuu) ∣
   fuv (D.block i) (fuC i Crt) (kgc i r P)}
 zero_mem':=fun r _=>by simp
 add_mem':=fun {P Q} hP hQ r hr=>by
  rw[map_add,map_add];exact dvd_add (hP r hr) (hQ r hr)
 smul_mem':=fun c {P} hP r hr=>by
  rw[map_smul,map_smul,Algebra.smul_def];exact dvd_mul_of_dvd_right (hP r hr) _
lemma kgg(i:Fin 2)(r:ℕ)(P:dZ1):
  kgc i r P=kgd i r P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[kcu]
 apply MvPolynomial.ext;intro u
 exact kco i r P e a u
lemma mvt(i j:Fin 2)(r1 r2:ℕ)(P:dZ1):
  kgc i r1 (kgc j r2 P)=kgc j r2 (kgc i r1 P):=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro u
 change ftM (kgc i r1 (kgc j r2 P)) e a u =
  ftM (kgc j r2 (kgc i r1 P)) e a u
 rw[kco,kco,kfT,kfT]
 change ((u i+r1).choose r1:L) *
   ftM (kgc j r2 P) e a (u+Finsupp.single i r1) =
  ((u j+r2).choose r2:L) *
   ftM (kgc i r1 P) e a (u+Finsupp.single j r2)
 rw[kco,kco,kfT,kfT]
 have hadd:u+Finsupp.single i r1+Finsupp.single j r2 =
   u+Finsupp.single j r2+Finsupp.single i r1:=by abel
 rw[hadd]
 by_cases hij:i=j
 · subst hij
   have h1:(u+Finsupp.single i r1) i=u i+r1:=by simp
   have h2:(u+Finsupp.single i r2) i=u i+r2:=by simp
   rw[h1,h2]
   have hbin:(u i+r1).choose r1*(u i+r1+r2).choose r2 =
     (u i+r2).choose r2*(u i+r2+r1).choose r1:=by
    have ha:=Nat.choose_mul (n:=u i+r1+r2) (k:=r1+r2) (s:=r1) (by omega)
    have hb:=Nat.choose_mul (n:=u i+r1+r2) (k:=r1+r2) (s:=r2) (by omega)
    have hc:(r1+r2).choose r1=(r1+r2).choose r2:=by
     rw[Nat.choose_symm_add]
    have h1':u i+r1+r2-r1=u i+r2:=by omega
    have h2':u i+r1+r2-r2=u i+r1:=by omega
    have h3':r1+r2-r1=r2:=by omega
    have h4':r1+r2-r2=r1:=by omega
    rw[h1',h3'] at ha
    rw[h2',h4', ←hc] at hb
    have hsame:(u i+r1+r2).choose r1*(u i+r2).choose r2 =
      (u i+r1+r2).choose r2*(u i+r1).choose r1:=ha.symm.trans hb
    have heq:u i+r2+r1=u i+r1+r2:=by omega
    rw[heq];linarith
   have hcast:(((u i+r1).choose r1*(u i+r1+r2).choose r2:ℕ):L) =
     (((u i+r2).choose r2*(u i+r2+r1).choose r1:ℕ):L):=congrArg Nat.cast hbin
   push_cast at hcast
   set cval:L:=((P.coeff e).coeff a).coeff (u+Finsupp.single i r2+Finsupp.single i r1)
   calc ((u i+r1).choose r1:L)*(((u i+r1+r2).choose r2:L)*cval)
     = (((u i+r1).choose r1:L)*((u i+r1+r2).choose r2:L))*cval:=by ring
    _=(((u i+r2).choose r2:L)*((u i+r2+r1).choose r1:L))*cval:=by rw[hcast]
    _=((u i+r2).choose r2:L)*(((u i+r2+r1).choose r1:L)*cval):=by ring
 · have h1:(u+Finsupp.single i r1) j=u j:=by
    simp[Finsupp.single_eq_of_ne (Ne.symm hij)]
   have h2:(u+Finsupp.single j r2) i=u i:=by
    simp[Finsupp.single_eq_of_ne hij]
   rw[h1,h2];ring
lemma mvo(word:I→ L)(S:ℕ)(i:Fin 2)(r:ℕ)
  {P:dZ1}(hP:P∈ft7 word S):
  kgc i r P∈ft7 word S:=by
 intro k e a u hlt
 rw[kb1,kco,kfT]
 have h0:ftM (ftL (d0b k) (word k) P) e a (u+Finsupp.single i r)=0:=
  hP k e a (u+Finsupp.single i r) hlt
 change ((u i+r).choose r:L)*ftM (ftL (d0b k) (word k) P) e a (u+Finsupp.single i r)=0
 rw[h0,mul_zero]
def mvp(i:Fin 2)(m:ℕ):ftJ →ₗ[L] ftJ where
 toFun q:= ∑u∈q.support.filter (fun u=>u (ke9 i)=m),
  MvPolynomial.monomial (u-Finsupp.single (ke9 i) m) (q.coeff u)
 map_add' q1 q2:=by
  classical
  apply MvPolynomial.ext;intro s
  have hraw (q:ftJ):
    (∑u∈q.support.filter (fun u=>u (ke9 i)=m),
     MvPolynomial.monomial (u-Finsupp.single (ke9 i) m) (q.coeff u)).coeff s =
    if s (ke9 i)=0 then q.coeff (s+Finsupp.single (ke9 i) m) else 0:=by
   rw[MvPolynomial.coeff_sum]
   simp_rw [MvPolynomial.coeff_monomial]
   split_ifs with hs0
   · set u0:=s+Finsupp.single (ke9 i) m
     have hu0_sub:u0-Finsupp.single (ke9 i) m=s:=by
      ext j;simp only[u0,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
      split_ifs<;>omega
     have hu0_oth:u0 (ke9 i)=m:=by simp[u0,hs0]
     by_cases hmem:u0∈q.support
     · rw[Finset.sum_eq_single u0]
       · rw[if_pos hu0_sub]
       · intro u hu hne
         have hu_oth:=(Finset.mem_filter.mp hu).2
         rw[if_neg];intro heq;apply hne
         ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
         simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
         simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
         split_ifs at hj ⊢ with hji
         · subst hji;omega
         · omega
       · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨hmem,hu0_oth⟩)).elim
     · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp hmem]
       intro u hu
       have hu_oth:=(Finset.mem_filter.mp hu).2
       rw[if_neg];intro heq
       apply hmem
       have hueq:u=u0:=by
        ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
        simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
        simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
        split_ifs at hj ⊢ with hji
        · subst hji;omega
        · omega
       rw[←hueq];exact(Finset.mem_filter.mp hu).1
   · apply Finset.sum_eq_zero;intro u hu
     have hu_oth:=(Finset.mem_filter.mp hu).2
     rw[if_neg];intro heq
     have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f (ke9 i)) heq
     simp[hu_oth] at hj;exact hs0 hj.symm
  rw[MvPolynomial.coeff_add,hraw,hraw,hraw,MvPolynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c q:=by
  classical
  apply MvPolynomial.ext;intro s
  have hraw (q0:ftJ):
    (∑u∈q0.support.filter (fun u=>u (ke9 i)=m),
     MvPolynomial.monomial (u-Finsupp.single (ke9 i) m) (q0.coeff u)).coeff s =
    if s (ke9 i)=0 then q0.coeff (s+Finsupp.single (ke9 i) m) else 0:=by
   rw[MvPolynomial.coeff_sum]
   simp_rw [MvPolynomial.coeff_monomial]
   split_ifs with hs0
   · set u0:=s+Finsupp.single (ke9 i) m
     have hu0_sub:u0-Finsupp.single (ke9 i) m=s:=by
      ext j;simp only[u0,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
      split_ifs<;>omega
     have hu0_oth:u0 (ke9 i)=m:=by simp[u0,hs0]
     by_cases hmem:u0∈q0.support
     · rw[Finset.sum_eq_single u0]
       · rw[if_pos hu0_sub]
       · intro u hu hne
         have hu_oth:=(Finset.mem_filter.mp hu).2
         rw[if_neg];intro heq;apply hne
         ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
         simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
         simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
         split_ifs at hj ⊢ with hji
         · subst hji;omega
         · omega
       · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨hmem,hu0_oth⟩)).elim
     · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp hmem]
       intro u hu
       have hu_oth:=(Finset.mem_filter.mp hu).2
       rw[if_neg];intro heq
       apply hmem
       have hueq:u=u0:=by
        ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
        simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
        simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
        split_ifs at hj ⊢ with hji
        · subst hji;omega
        · omega
       rw[←hueq];exact(Finset.mem_filter.mp hu).1
   · apply Finset.sum_eq_zero;intro u hu
     have hu_oth:=(Finset.mem_filter.mp hu).2
     rw[if_neg];intro heq
     have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f (ke9 i)) heq
     simp[hu_oth] at hj;exact hs0 hj.symm
  change (∑u∈(c•q).support.filter (fun u=>u (ke9 i)=m),
    MvPolynomial.monomial (u-Finsupp.single (ke9 i) m) ((c•q).coeff u)).coeff s =
   (c • ∑u∈q.support.filter (fun u=>u (ke9 i)=m),
    MvPolynomial.monomial (u-Finsupp.single (ke9 i) m) (q.coeff u)).coeff s
  rw[MvPolynomial.coeff_smul,hraw,hraw,MvPolynomial.coeff_smul,smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
lemma mvl(i:Fin 2)(m:ℕ)(q:ftJ)(s:Exponent):
  (mvp i m q).coeff s =
   if s (ke9 i)=0 then q.coeff (s+Finsupp.single (ke9 i) m) else 0:=by
 classical
 change (∑u∈q.support.filter (fun u=>u (ke9 i)=m),
  MvPolynomial.monomial (u-Finsupp.single (ke9 i) m) (q.coeff u)).coeff s=_
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 split_ifs with hs0
 · set u0:=s+Finsupp.single (ke9 i) m
   have hu0_sub:u0-Finsupp.single (ke9 i) m=s:=by
    ext j;simp only[u0,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
    split_ifs<;>omega
   have hu0_oth:u0 (ke9 i)=m:=by simp[u0,hs0]
   by_cases hmem:u0∈q.support
   · rw[Finset.sum_eq_single u0]
     · rw[if_pos hu0_sub]
     · intro u hu hne
       have hu_oth:=(Finset.mem_filter.mp hu).2
       rw[if_neg];intro heq;apply hne
       ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
       simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
       simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
       split_ifs at hj ⊢ with hji
       · subst hji;omega
       · omega
     · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨hmem,hu0_oth⟩)).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp hmem]
     intro u hu
     have hu_oth:=(Finset.mem_filter.mp hu).2
     rw[if_neg];intro heq
     apply hmem
     have hueq:u=u0:=by
      ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
      simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
      simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
      split_ifs at hj ⊢ with hji
      · subst hji;omega
      · omega
     rw[←hueq];exact(Finset.mem_filter.mp hu).1
 · apply Finset.sum_eq_zero;intro u hu
   have hu_oth:=(Finset.mem_filter.mp hu).2
   rw[if_neg];intro heq
   have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f (ke9 i)) heq
   simp[hu_oth] at hj;exact hs0 hj.symm
def kfa(i:Fin 2)(m:ℕ):dZ1 →ₗ[L] dZ1:=
 dZX.dZY.mjw (dZX.dZY.mju (mvp i m))
lemma kcn(i:Fin 2)(m:ℕ)(P:dZ1)(e:Fin 3 →₀ ℕ)(a:ℕ)(s:Exponent):
  ftM (kfa i m P) e a s =
   if s (ke9 i)=0 then ftM P e a (s+Finsupp.single (ke9 i) m) else 0:=by
 simp only[ftM,kfa,dZX.dZY.mjn,
  dZX.dZY.mjl,mvl]
lemma kfb(i:Fin 2)(r m:ℕ)(P:dZ1):
  kfa i m (kgc (ke9 i) r P) =
   ((m+r).choose r:L)•kfa i (m+r) P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro s
 change ftM (kfa i m (kgc (ke9 i) r P)) e a s =
  ftM (((m+r).choose r:L)•kfa i (m+r) P) e a s
 rw[dZX.dZY.ftO,kcn,kcn]
 split_ifs with hs0
 · rw[kco,kfT]
   have h1:(s+Finsupp.single (ke9 i) m) (ke9 i)=m:=by simp[hs0]
   have h2:s+Finsupp.single (ke9 i) m+Finsupp.single (ke9 i) r =
     s+Finsupp.single (ke9 i) (m+r):=by
    rw[add_assoc, ←Finsupp.single_add]
   rw[h1,h2];rfl
 · rw[mul_zero]
lemma kgk(i:Fin 2)(N:ℕ)(P:dZ1)
  (hN:∀e a s,ftM P e a s≠0→s (ke9 i)≤N):
  P= ∑m∈Finset.range (N+1),
   kfa i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m)):=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro s
 change ftM P e a s =
  (((∑m∈Finset.range (N+1),
   kfa i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m))).coeff e).coeff a).coeff s
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
 have hterm (m:ℕ):
   (((kfa i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m))).coeff e).coeff a).coeff s =
   if s (ke9 i)=m then ftM P e a s else 0:=by
  rw[mul_comm,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.coeff_monomial_mul']
  by_cases hle:Finsupp.single (ke9 i) m≤ s
  · rw[if_pos hle,show(((kfa i m P).coeff e).coeff a).coeff (s-Finsupp.single (ke9 i) m) =
      ftM (kfa i m P) e a (s-Finsupp.single (ke9 i) m) from rfl,
     kcn,one_mul]
    have hsub_oth:(s-Finsupp.single (ke9 i) m) (ke9 i)=s (ke9 i)-m:=by simp
    have hge:m≤ s (ke9 i):=by simpa using hle (ke9 i)
    by_cases heq:s (ke9 i)=m
    · rw[if_pos (by omega),if_pos heq]
      congr 1;ext j
      simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply]
      split_ifs with hji
      · subst hji;omega
      · omega
    · rw[if_neg (by omega),if_neg heq]
  · rw[if_neg hle]
    have hnot:s (ke9 i)≠m:=by
     intro heq;apply hle;rw[Finsupp.le_def];intro j
     simp only[Finsupp.single_apply]
     split_ifs with hji
     · subst hji;omega
     · exact Nat.zero_le _
    rw[if_neg hnot]
 rw[Finset.sum_congr rfl (fun m _=>hterm m)]
 by_cases hleN:s (ke9 i)≤N
 · rw[Finset.sum_eq_single (s (ke9 i))]
   · simp
   · intro m _ hm;rw[if_neg hm.symm]
   · intro hnot;exact(hnot (Finset.mem_range.mpr (by omega))).elim
 · rw[Finset.sum_eq_zero]
   · by_contra hnz;exact hleN (hN e a s hnz)
   · intro m hm;rw[Finset.mem_range] at hm;rw[if_neg (by omega)]
def ful{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g:ℕ):Submodule L dZ1 where
 carrier:={P | ∀m:ℕ,kfa i m P∈mvq Crt i Lpole g}
 zero_mem':=fun m=>by rw[map_zero];exact Submodule.zero_mem _
 add_mem':=fun {P Q} hP hQ m=>by rw[map_add];exact Submodule.add_mem _ (hP m) (hQ m)
 smul_mem':=fun c {P} hP m=>by rw[map_smul];exact Submodule.smul_mem _ c (hP m)
lemma mvv{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g r:ℕ){P:dZ1}
  (hP:P∈ful Crt i Lpole g):
  kgc (ke9 i) r P∈ful Crt i Lpole g:=by
 intro m
 rw[kfb]
 exact Submodule.smul_mem _ _ (hP (m+r))
lemma fuz{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g:ℕ){P:dZ1}
  (hP:P∈ful Crt i Lpole g):
  P∈mvq Crt i Lpole g:=by
 classical
 let N:ℕ:=P.support.sup fun e=>(P.coeff e).support.sup fun a=>
  ((P.coeff e).coeff a).support.sup fun s=>s (ke9 i)
 have hN:∀e a s,ftM P e a s≠0→s (ke9 i)≤N:=by
  intro e a s hnz
  have hs:s∈((P.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
  have ha:a∈(P.coeff e).support:=
   Polynomial.mem_support_iff.mpr (fun h=>hnz (by simp[ftM,h]))
  have he:e∈P.support:=
   MvPolynomial.mem_support_iff.mpr (fun h=>hnz (by simp[ftM,h]))
  exact(Finset.le_sup (f:=fun s:Exponent=>s (ke9 i)) hs).trans
   ((Finset.le_sup (f:=fun a=>((P.coeff e).coeff a).support.sup fun s=>s (ke9 i)) ha).trans
    (Finset.le_sup (f:=fun e=>(P.coeff e).support.sup fun a=>
     ((P.coeff e).coeff a).support.sup fun s=>s (ke9 i)) he))
 have hsum:=kgk i N P hN
 intro r hr
 rw[hsum,map_sum,map_sum]
 refine Finset.dvd_sum fun m _=> ?_
 have hcomm:kgc i r
   (kfa i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m))) =
   kgc i r (kfa i m P) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m)):=by
  have hoth_ne:ke9 i≠i:=by fin_cases i<;>decide
  apply MvPolynomial.ext;intro e
  apply Polynomial.ext;intro a
  apply MvPolynomial.ext;intro s
  change ftM (kgc i r _) e a s =
   (((kgc i r (kfa i m P) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m))).coeff e).coeff a).coeff s
  rw[kco,kfT,mul_comm (kfa i m P),
   MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.coeff_monomial_mul',mul_comm (kgc i r (kfa i m P)),
   MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.coeff_monomial_mul']
  have hiff:Finsupp.single (ke9 i) m≤ s+Finsupp.single i r↔
    Finsupp.single (ke9 i) m≤ s:=by
   constructor<;>intro h j
   · have hj:=h j
     by_cases hji:j=ke9 i
     · subst hji;simpa[Finsupp.single_eq_of_ne hoth_ne] using hj
     · simp[Finsupp.single_eq_of_ne hji]
   · exact(h j).trans (by simp)
  by_cases hle:Finsupp.single (ke9 i) m≤ s
  · rw[if_pos (hiff.mpr hle),if_pos hle,one_mul,one_mul]
    change ((s i+r).choose r:L)*_=ftM (kgc i r (kfa i m P)) e a
     (s-Finsupp.single (ke9 i) m)
    rw[kco,kfT]
    have hsi:(s-Finsupp.single (ke9 i) m) i=s i:=by
     simp[Finsupp.single_eq_of_ne hoth_ne.symm]
    have hsub:s+Finsupp.single i r-Finsupp.single (ke9 i) m =
      s-Finsupp.single (ke9 i) m+Finsupp.single i r:=by
     ext j
     have hjm:=hle j
     simp only[Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply] at hjm ⊢
     split_ifs<;>omega
    rw[hsi,hsub]
  · rw[if_neg (fun h=>hle (hiff.mp h)),if_neg hle,mul_zero]
 rw[hcomm,map_mul]
 exact dvd_mul_of_dvd_left (hP m r hr) _
def keK{R:Type} [CommRing R](M:Polynomial (Seed R))(Q:kbT R):
  kbT R:=
 ∑e∈Q.support,MvPolynomial.monomial e (Q.coeff e %ₘ M)
lemma kcs{R:Type} [CommRing R](M:Polynomial (Seed R))(hM:M.Monic)
  (Q:kbT R)(e:Fin 3 →₀ ℕ):
  (keK M Q).coeff e=Q.coeff e %ₘ M:=by
 classical
 unfold keK
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases he:e∈Q.support
 · rw[Finset.sum_eq_single e]
   · rw[if_pos rfl]
   · intro d _ hde;rw[if_neg hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.zero_modByMonic]
   intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd);rw[if_neg hde]
lemma keL{R:Type} [CommRing R](M:Polynomial (Seed R))(hM:M.Monic)
  (P Q:kbT R):
  keK M (P+Q)=keK M P+keK M Q:=by
 apply MvPolynomial.ext;intro e
 rw[MvPolynomial.coeff_add,kcs M hM,kcs M hM,
  kcs M hM,MvPolynomial.coeff_add,Polynomial.add_modByMonic]
lemma keM{R:Type} [CommRing R](M:Polynomial (Seed R))(hM:M.Monic)
  (c:R)(P:kbT R):
  keK M (c•P)=c•keK M P:=by
 rcases subsingleton_or_nontrivial R with hsub | hnt
 · haveI:Subsingleton (kbT R):=inferInstance
   exact Subsingleton.elim _ _
 · haveI:Nontrivial (Seed R):=inferInstance
   apply MvPolynomial.ext;intro e
   rw[MvPolynomial.coeff_smul,kcs M hM,kcs M hM,
    MvPolynomial.coeff_smul]
   have hsmul (f:Polynomial (Seed R)):c•f=Polynomial.C (MvPolynomial.C c)*f:=by
    apply Polynomial.ext;intro n
    rw[Polynomial.coeff_smul,Polynomial.coeff_C_mul,MvPolynomial.smul_eq_C_mul]
   rw[hsmul,hsmul]
   have hC:(Polynomial.C (MvPolynomial.C c):Polynomial (Seed R))*(P.coeff e %ₘ M) +
     M*(Polynomial.C (MvPolynomial.C c)*(P.coeff e /ₘ M)) =
     Polynomial.C (MvPolynomial.C c)*P.coeff e:=by
    have hdiv:=Polynomial.modByMonic_add_div (P.coeff e) M
    calc _=Polynomial.C (MvPolynomial.C c)*(P.coeff e %ₘ M+M*(P.coeff e /ₘ M)):=by ring
     _=Polynomial.C (MvPolynomial.C c)*P.coeff e:=by rw[hdiv]
   have hdeg:(Polynomial.C (MvPolynomial.C c)*(P.coeff e %ₘ M)).degree<M.degree:=by
    calc (Polynomial.C (MvPolynomial.C c)*(P.coeff e %ₘ M)).degree
      ≤ (Polynomial.C (MvPolynomial.C c)).degree+(P.coeff e %ₘ M).degree:=
       Polynomial.degree_mul_le _ _
     _≤0+(P.coeff e %ₘ M).degree:=
       add_le_add_left Polynomial.degree_C_le _
     _=(P.coeff e %ₘ M).degree:=zero_add _
     _<M.degree:=Polynomial.degree_modByMonic_lt _ hM
   rw[←hC,Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M _),add_zero,
    (Polynomial.modByMonic_eq_self_iff hM).mpr hdeg]
def kel{R S:Type} [CommRing R][CommRing S](φ:R →+* S):
  kbT R →+* kbT S:=
 MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.map φ))
lemma kcr{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (P:kbT R)(e:Fin 3 →₀ ℕ)(a:ℕ)(s:Exponent):
  kgb (kel φ P) e a s=φ (kgb P e a s):=by
 simp[kgb,kel,MvPolynomial.coeff_map,Polynomial.coeff_map]
lemma ken{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (M:Polynomial (Seed R))(hM:M.Monic)(P:kbT R):
  kel φ (keK M P) =
   keK (M.map (MvPolynomial.map φ)) (kel φ P):=by
 apply MvPolynomial.ext;intro e
 have hM':(M.map (MvPolynomial.map φ)).Monic:=hM.map _
 rw[kel,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,kcs M hM,
  kcs _ hM',MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.map_modByMonic _ hM]
def kge{R:Type} [CommRing R](i:Fin 2)(r:ℕ)(P:kbT R):
  kbT R:=
 ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support,Polynomial.monomial a
   (kbD.kfS (R:=R) i r ((P.coeff e).coeff a)))
lemma kcv{R:Type} [CommRing R](i:Fin 2)(r:ℕ)(P:kbT R)
  (e:Fin 3 →₀ ℕ)(a:ℕ):
  ((kge i r P).coeff e).coeff a =
   kbD.kfS (R:=R) i r ((P.coeff e).coeff a):=by
 classical
 unfold kge
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
     by_cases ha:a∈(P.coeff e).support
     · rw[Finset.sum_eq_single a]
       · simp
       · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
       · intro h';exact(h' ha).elim
     · rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp ha,map_zero]
       intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
   · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
   intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
lemma mvn{R S:Type} [CommRing R][CommRing S](φ:R →+* S)(i:Fin 2)(r:ℕ)
  (p:Seed R):
  MvPolynomial.map φ (kbD.kfS (R:=R) i r p) =
   kbD.kfS (R:=S) i r (MvPolynomial.map φ p):=by
 change MvPolynomial.map φ ((kbD.translation i p).coeff r) =
  (kbD.translation i (MvPolynomial.map φ p)).coeff r
 rw[←Polynomial.coeff_map]
 have h1:(kbD.translation (R:=R) i p).map (MvPolynomial.map φ) =
   kbD.translation (R:=S) i (MvPolynomial.map φ p):=by
  have hhom:(Polynomial.mapRingHom (MvPolynomial.map φ)).comp
     (kbD.translation (R:=R) i).toRingHom =
    (kbD.translation (R:=S) i).toRingHom.comp (MvPolynomial.map φ):=by
   apply MvPolynomial.ringHom_ext
   · intro c;simp[kbD.translation]
   · intro j;by_cases h:j=i<;>simp[kbD.translation,h]
  exact RingHom.congr_fun hhom p
 exact congrArg (fun f:Polynomial (Seed S)=>f.coeff r) h1
lemma keo{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (i:Fin 2)(r:ℕ)(P:kbT R):
  kel φ (kge i r P)=kge i r (kel φ P):=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[kel,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
  kcv,kcv,mvn,MvPolynomial.coeff_map,
  Polynomial.coe_mapRingHom,Polynomial.coeff_map]
lemma kgf{F:Type} [Field F](i:Fin 2)(r:ℕ)(P:kbT F):
  kge i r P=kgd i r P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[kcv,kcu]
def kcm{R:Type} [CommRing R](Dcap:ℕ)
  (H_seed num:Polynomial (Seed R))(den:Seed R)(Q:kbT R):kbT R:=
 let dC:kbT R:=MvPolynomial.C (Polynomial.C den)
 let y0:kbT R:=dC*(MvPolynomial.C H_seed*MvPolynomial.X 0)+MvPolynomial.C num
 let y1:kbT R:=dC*(MvPolynomial.C H_seed*MvPolynomial.X 1 +
   MvPolynomial.C H_seed.derivative*MvPolynomial.X 0)+MvPolynomial.C num.derivative
 let y2:kbT R:=dC*(MvPolynomial.C H_seed*MvPolynomial.X 2 +
   MvPolynomial.C H_seed.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 H_seed)*MvPolynomial.X 0)+MvPolynomial.C (hasse2 num)
 ∑e∈Q.support,
  MvPolynomial.C (Polynomial.C (den^(Dcap-(e 0+e 1+e 2)))) *
   MvPolynomial.C (Q.coeff e)*y0^(e 0)*y1^(e 1)*y2^(e 2)
lemma kem{F:Type} [Field F](φ:Parameter →+* F)
  (Dcap:ℕ)(H_param:Polynomial Parameter)
  (num:Polynomial (Seed Parameter))(den:Seed Parameter)
  (hden:MvPolynomial.map φ den≠0)
  (Q:kbT Parameter)(hQ:∀e∈Q.support,e 0+e 1+e 2≤Dcap):
  MvPolynomial.map (Polynomial.mapRingHom (kfU φ))
    (kcm Dcap (H_param.map MvPolynomial.C) num den Q) =
   MvPolynomial.C (Polynomial.C (kfU φ den^Dcap)) *
    fuv (H_param.map φ) (liftAt φ num den) (kel φ Q):=by
 set dF:kbN F:=kfU φ den
 have hdF_ne:dF≠0:=kfV φ hden
 set H_F:Polynomial (kbN F):=(H_param.map φ).map (algebraMap F (kbN F))
 have hH_map:(H_param.map MvPolynomial.C).map (kfU φ)=H_F:=by
  dsimp only[H_F]
  rw[Polynomial.map_map,Polynomial.map_map]
  congr 1;apply RingHom.ext;intro x
  simp only[RingHom.comp_apply,kfU,MvPolynomial.map_C]
  rw[IsScalarTower.algebraMap_apply F (Seed F) (kbN F),MvPolynomial.algebraMap_eq]
 have hnum_map:num.map (kfU φ)=Polynomial.C dF*liftAt φ num den:=by
  rw[liftAt,Polynomial.smul_eq_C_mul, ←mul_assoc, ←map_mul]
  change num.map (kfU φ)=Polynomial.C (dF*dF⁻¹)*num.map (kfU φ)
  rw[mul_inv_cancel₀ hdF_ne,map_one,one_mul]
 have hnum_deriv:num.derivative.map (kfU φ) =
   Polynomial.C dF*(liftAt φ num den).derivative:=by
  rw[←Polynomial.derivative_map,hnum_map,Polynomial.derivative_C_mul]
 have hnum_hasse2:(hasse2 num).map (kfU φ) =
   Polynomial.C dF*hasse2 (liftAt φ num den):=by
  rw[←kdK,hnum_map,kdL,kdH,Polynomial.derivative_C,
   zero_mul,zero_mul,add_zero,add_zero]
 set f0:ftH (kbN F):=
  MvPolynomial.C H_F*MvPolynomial.X 0+MvPolynomial.C (liftAt φ num den)
 set f1:ftH (kbN F):=
  MvPolynomial.C H_F*MvPolynomial.X 1+MvPolynomial.C H_F.derivative*MvPolynomial.X 0 +
   MvPolynomial.C (liftAt φ num den).derivative
 set f2:ftH (kbN F):=
  MvPolynomial.C H_F*MvPolynomial.X 2+MvPolynomial.C H_F.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 H_F)*MvPolynomial.X 0+MvPolynomial.C (hasse2 (liftAt φ num den))
 have hmap_as_sum:kel φ Q =
   ∑e∈Q.support,MvPolynomial.monomial e ((Q.coeff e).map (MvPolynomial.map φ)):=by
  conv_lhs=>rw[Q.as_sum]
  rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  simp[kel]
 rw[hmap_as_sum,map_sum,Finset.mul_sum]
 unfold kcm
 rw[map_sum]
 apply Finset.sum_congr rfl;intro e he
 have hq:e 0+e 1+e 2≤Dcap:=hQ e he
 have hy0:MvPolynomial.map (Polynomial.mapRingHom (kfU φ))
   (MvPolynomial.C (Polynomial.C den)*(MvPolynomial.C (H_param.map MvPolynomial.C)*MvPolynomial.X 0) +
    MvPolynomial.C num)=MvPolynomial.C (Polynomial.C dF)*f0:=by
  simp only[map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
   Polynomial.map_C,hH_map,hnum_map,f0,dF]
  ring
 have hy1:MvPolynomial.map (Polynomial.mapRingHom (kfU φ))
   (MvPolynomial.C (Polynomial.C den)*(MvPolynomial.C (H_param.map MvPolynomial.C)*MvPolynomial.X 1 +
    MvPolynomial.C (H_param.map MvPolynomial.C).derivative*MvPolynomial.X 0) +
    MvPolynomial.C num.derivative)=MvPolynomial.C (Polynomial.C dF)*f1:=by
  simp only[map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
   Polynomial.map_C, ←Polynomial.derivative_map,hH_map,hnum_deriv,f1,dF]
  ring
 have hy2:MvPolynomial.map (Polynomial.mapRingHom (kfU φ))
   (MvPolynomial.C (Polynomial.C den)*(MvPolynomial.C (H_param.map MvPolynomial.C)*MvPolynomial.X 2 +
    MvPolynomial.C (H_param.map MvPolynomial.C).derivative*MvPolynomial.X 1 +
    MvPolynomial.C (hasse2 (H_param.map MvPolynomial.C))*MvPolynomial.X 0) +
    MvPolynomial.C (hasse2 num))=MvPolynomial.C (Polynomial.C dF)*f2:=by
  simp only[map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
   Polynomial.map_C, ←Polynomial.derivative_map, ←kdK,hH_map,hnum_hasse2,f2,dF]
  ring
 have hrhs_mon:fuv (H_param.map φ) (liftAt φ num den)
   (MvPolynomial.monomial e ((Q.coeff e).map (MvPolynomial.map φ))) =
   MvPolynomial.C ((Q.coeff e).map (kfU φ))*f0^(e 0)*f1^(e 1)*f2^(e 2):=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
   Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow]
  have hC:fuv (H_param.map φ) (liftAt φ num den)
    (MvPolynomial.C ((Q.coeff e).map (MvPolynomial.map φ))) =
    MvPolynomial.C ((Q.coeff e).map (kfU φ)):=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _)=_
   rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_map]
   rfl
  have hX0:fuv (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 0)=f0:=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=f0
   rw[MvPolynomial.eval₂Hom_X'];rfl
  have hX1:fuv (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 1)=f1:=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=f1
   rw[MvPolynomial.eval₂Hom_X'];rfl
  have hX2:fuv (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 2)=f2:=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=f2
   rw[MvPolynomial.eval₂Hom_X'];rfl
  rw[hC,hX0,hX1,hX2];ring
 rw[hrhs_mon]
 simp only[map_mul,map_pow,hy0,hy1,hy2,MvPolynomial.map_C,Polynomial.coe_mapRingHom,
  Polynomial.map_C,map_pow (kfU φ)]
 have hpow:(MvPolynomial.C (Polynomial.C (kfU φ den)):ftH (kbN F))^(Dcap-(e 0+e 1+e 2)) *
   (MvPolynomial.C (Polynomial.C (kfU φ den)))^(e 0) *
   (MvPolynomial.C (Polynomial.C (kfU φ den)))^(e 1) *
   (MvPolynomial.C (Polynomial.C (kfU φ den)))^(e 2) =
   MvPolynomial.C (Polynomial.C (kfU φ den))^Dcap:=by
  have hexp:Dcap-(e 0+e 1+e 2)+e 0+e 1+e 2=Dcap:=by omega
  rw[←pow_add, ←pow_add, ←pow_add,hexp]
 rw[mul_pow,mul_pow,mul_pow, ←hpow];ring
private lemma mvw{R:Type*} [CommRing R](a:R)(f:Polynomial R):
  Polynomial.taylor a f=f.comp (Polynomial.X+Polynomial.C a):=by
 induction f using Polynomial.induction_on' with
 | add f1 f2 h1 h2=>rw[map_add,Polynomial.add_comp,h1,h2]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial, ←Polynomial.taylorAlgHom_apply,map_mul,map_pow,
   Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,
   Polynomial.taylor_X,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,
   Polynomial.X_comp]
def kf4{F:Type} [Field F](α:F):kbT F →ₐ[F] kbT F:=
 MvPolynomial.mapAlgHom (R:=F)
  ((Polynomial.taylorAlgHom (R:=Seed F) (MvPolynomial.C α)).restrictScalars F)
lemma kf5{F:Type} [Field F](α:F)(i:Fin 2)(r:ℕ)(P:kbT F):
  kf4 α (kgd i r P)=kgd i r (kf4 α P):=by
 apply MvPolynomial.ext;intro e
 have h1:(kf4 α (kgd i r P)).coeff e =
   Polynomial.taylor (MvPolynomial.C α) ((kgd i r P).coeff e):=rfl
 have h2:(kf4 α P).coeff e=Polynomial.taylor (MvPolynomial.C α) (P.coeff e):=rfl
 rw[h1]
 apply Polynomial.ext;intro a
 rw[kcu,h2]
 have htay (q:Polynomial (Seed F)):
   (Polynomial.taylor (MvPolynomial.C α) q).coeff a =
    ∑k∈q.support,if a≤k then (k.choose a:F)•(α^(k-a)•q.coeff k) else 0:=by
  conv_lhs=>rw[q.as_sum_support,map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl;intro k _
  have hmon:Polynomial.taylor (MvPolynomial.C α) (Polynomial.monomial k (q.coeff k)) =
    Polynomial.C (q.coeff k)*(Polynomial.X+Polynomial.C (MvPolynomial.C α))^k:=by
   rw[←Polynomial.C_mul_X_pow_eq_monomial, ←Polynomial.taylorAlgHom_apply,map_mul,map_pow,
    Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,
    Polynomial.taylor_X]
  rw[hmon,Polynomial.coeff_C_mul,add_pow,Polynomial.finsetSum_coeff]
  by_cases hak:a≤k
  · rw[if_pos hak,Finset.sum_eq_single a]
    · rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
       Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,Polynomial.coeff_C_zero,
       ←map_pow MvPolynomial.C, ←MvPolynomial.C_eq_natCast,
       MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul];ring
    · intro j _ hja
      rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
       Polynomial.coeff_X_pow_mul']
      split_ifs with hja'
      · rw[Polynomial.coeff_C,if_neg (by omega)]
      · rfl
    · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
  · rw[if_neg hak]
    have h0: ∑x∈Finset.range (k+1),
      ((Polynomial.X:Polynomial (Seed F))^x*Polynomial.C (MvPolynomial.C α)^(k-x) *
       ((k.choose x:ℕ):Polynomial (Seed F))).coeff a=0:=by
     apply Finset.sum_eq_zero;intro j hj
     rw[Finset.mem_range] at hj
     rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
      Polynomial.coeff_X_pow_mul',if_pos (by omega),Polynomial.coeff_C,if_neg (by omega)]
    rw[h0,mul_zero]
 have hsub:((kgd i r P).coeff e).support⊆(P.coeff e).support:=by
  intro k hk
  rw[Polynomial.mem_support_iff,kcu] at hk
  exact Polynomial.mem_support_iff.mpr fun h0=>hk (by rw[h0,map_zero])
 rw[htay,htay,map_sum]
 rw[Finset.sum_subset hsub (fun k _ hnot=>by
  have h0:((kgd i r P).coeff e).coeff k=0:=Polynomial.notMem_support_iff.mp hnot
  simp[h0])]
 apply Finset.sum_congr rfl;intro k _
 split_ifs with hak
 · rw[map_smul,map_smul,kcu]
 · rw[map_zero]
def keN{F:Type} [Field F](Lpole:ℕ):kbT F →ₗ[F] kbT F where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support.filter (· < Lpole),Polynomial.monomial a ((P.coeff e).coeff a))
 map_add' P Q:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hraw (X0:kbT F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support.filter (· < Lpole),
      Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
    if a<Lpole then (X0.coeff e).coeff a else 0:=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support.filter (· < Lpole)
       · rw[Finset.sum_eq_single a]
         · simp[(Finset.mem_filter.mp ha).2]
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
           split_ifs with hlt
           · by_contra hnz;exact ha (Ne.symm hnz) hlt
           · rfl
         · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,ite_self]
     intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,hraw,hraw,hraw,MvPolynomial.coeff_add,
   Polynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c P:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hraw (X0:kbT F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support.filter (· < Lpole),
      Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
    if a<Lpole then (X0.coeff e).coeff a else 0:=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support.filter (· < Lpole)
       · rw[Finset.sum_eq_single a]
         · simp[(Finset.mem_filter.mp ha).2]
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
           split_ifs with hlt
           · by_contra hnz;exact ha (Ne.symm hnz) hlt
           · rfl
         · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,ite_self]
     intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
  change ((∑d∈(c•P).support,MvPolynomial.monomial d
    (∑b∈((c•P).coeff d).support.filter (· < Lpole),
     Polynomial.monomial b (((c•P).coeff d).coeff b))).coeff e).coeff a =
   ((c • ∑d∈P.support,MvPolynomial.monomial d
    (∑b∈(P.coeff d).support.filter (· < Lpole),
     Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,hraw,hraw,MvPolynomial.coeff_smul,
   Polynomial.coeff_smul]
  split_ifs<;>simp
lemma kct{F:Type} [Field F](Lpole:ℕ)(P:kbT F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((keN Lpole P).coeff e).coeff a=if a<Lpole then (P.coeff e).coeff a else 0:=by
 classical
 change ((∑d∈P.support,MvPolynomial.monomial d
  (∑b∈(P.coeff d).support.filter (· < Lpole),
   Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a=_
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
     by_cases ha:a∈(P.coeff e).support.filter (· < Lpole)
     · rw[Finset.sum_eq_single a]
       · simp[(Finset.mem_filter.mp ha).2]
       · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
       · intro h';exact(h' ha).elim
     · rw[Finset.sum_eq_zero]
       · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
         split_ifs with hlt
         · by_contra hnz;exact ha (Ne.symm hnz) hlt
         · rfl
       · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
   · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,ite_self]
   intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
lemma kcY{F:Type} [Field F](Lpole:ℕ)(P:kbT F):
  (MvPolynomial.C (Polynomial.X^Lpole:Polynomial (Seed F)):kbT F) ∣
   (P-keN Lpole P):=by
 classical
 refine⟨∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support.filter (Lpole≤ ·),
   Polynomial.monomial (a-Lpole) ((P.coeff e).coeff a)), ?_⟩
 apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
 rw[MvPolynomial.coeff_sub,Polynomial.coeff_sub,kct,MvPolynomial.coeff_C_mul,
  Polynomial.coeff_X_pow_mul',MvPolynomial.coeff_sum]
 by_cases hlt:a<Lpole
 · rw[if_pos hlt,sub_self,if_neg (by omega)]
 · rw[if_neg hlt,sub_zero,if_pos (by omega)]
   rw[Polynomial.finsetSum_coeff]
   by_cases he:e∈P.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(P.coeff e).support
       · rw[Finset.sum_eq_single a]
         · simp
         · intro b hb hba
           have hbl:=(Finset.mem_filter.mp hb).2
           rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (by omega)]
         · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨ha,by omega⟩)).elim
       · rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp ha]
         intro b hb
         have hbl:=(Finset.mem_filter.mp hb).2
         have hba:b≠a:=fun h=>ha (h ▸ (Finset.mem_filter.mp hb).1)
         rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (by omega)]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero]
     intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
lemma kdl{F:Type} [Field F](α:F)(Lpole:ℕ)
  (H_g:Polynomial F)(lift_g:Polynomial (kbN F))(res:kbN F)
  (hH_root:H_g.eval α=0)
  (hlift_val:lift_g.eval (algebraMap F (kbN F) α)=res)
  (Q:kbT F)
  (hker:(MvPolynomial.C (Polynomial.X^Lpole:Polynomial (kbN F)):ftH (kbN F)) ∣
   fuv Polynomial.X (Polynomial.C res) (kf4 α Q)):
  (MvPolynomial.C ((Polynomial.X-Polynomial.C (algebraMap F (kbN F) α))^Lpole:
    Polynomial (kbN F)):ftH (kbN F)) ∣
   fuv H_g lift_g Q:=by
 let inc:F →+* kbN F:=algebraMap F (kbN F)
 let H_sh:Polynomial F:=Polynomial.taylor α H_g
 obtain⟨U_sh,hU_sh⟩:Polynomial.X∣H_sh:=by
  rw[Polynomial.X_dvd_iff];simpa[H_sh,Polynomial.taylor_coeff_zero] using hH_root
 let lift_sh:Polynomial (kbN F):=Polynomial.taylor (inc α) lift_g
 obtain⟨Q_sh,hQ_sh⟩:Polynomial.X∣lift_sh-Polynomial.C res:=by
  rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero]
  simpa[lift_sh,Polynomial.taylor_coeff_zero] using sub_eq_zero.mpr hlift_val
 have hlift_eq:lift_sh=Polynomial.C res+Polynomial.X*Q_sh:=by
  rw[←hQ_sh];ring
 let U_F:Polynomial (kbN F):=U_sh.map inc
 have hH_F:H_sh.map inc=Polynomial.X*U_F:=by
  rw[hU_sh,Polynomial.map_mul,Polynomial.map_X]
 let Φ:ftH (kbN F) →ₐ[Polynomial (kbN F)] ftH (kbN F):=
  MvPolynomial.aeval
   ![MvPolynomial.C U_F*MvPolynomial.X 0+MvPolynomial.C Q_sh,
    MvPolynomial.C U_F*MvPolynomial.X 1+MvPolynomial.C U_F.derivative*MvPolynomial.X 0 +
     MvPolynomial.C Q_sh.derivative,
    MvPolynomial.C U_F*MvPolynomial.X 2+MvPolynomial.C U_F.derivative*MvPolynomial.X 1 +
     MvPolynomial.C (hasse2 U_F)*MvPolynomial.X 0+MvPolynomial.C (hasse2 Q_sh)]
 have hΦ_C (p:Polynomial (kbN F)):Φ (MvPolynomial.C p)=MvPolynomial.C p:=Φ.commutes p
 have hΦ_X0:Φ (MvPolynomial.X 0)=MvPolynomial.C U_F*MvPolynomial.X 0+MvPolynomial.C Q_sh:=by
  simp[Φ]
 have hΦ_X1:Φ (MvPolynomial.X 1)=MvPolynomial.C U_F*MvPolynomial.X 1 +
   MvPolynomial.C U_F.derivative*MvPolynomial.X 0+MvPolynomial.C Q_sh.derivative:=by
  simp[Φ]
 have hΦ_X2:Φ (MvPolynomial.X 2)=MvPolynomial.C U_F*MvPolynomial.X 2 +
   MvPolynomial.C U_F.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 U_F)*MvPolynomial.X 0+MvPolynomial.C (hasse2 Q_sh):=by
  simp[Φ]
 have hΦ_comp:Φ.toRingHom.comp (fuv Polynomial.X (Polynomial.C res)).toRingHom =
   (fuv H_sh lift_sh).toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    rw[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.toRingHom_eq_coe,
     AlgHom.toRingHom_eq_coe]
    have h1:fuv Polynomial.X (Polynomial.C res) (MvPolynomial.C p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (kbN F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    have h2:fuv H_sh lift_sh (MvPolynomial.C p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (kbN F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    change Φ (fuv Polynomial.X (Polynomial.C res) (MvPolynomial.C p)) =
     fuv H_sh lift_sh (MvPolynomial.C p)
    rw[h1,h2,hΦ_C]
  · intro j
    have hH_deriv:(H_sh.map inc).derivative=U_F+Polynomial.X*U_F.derivative:=by
     rw[hH_F,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul]
    have hH_hasse2:hasse2 (H_sh.map inc)=U_F.derivative+Polynomial.X*hasse2 U_F:=by
     rw[hH_F,kdL,Polynomial.derivative_X,kdI,one_mul,zero_mul,add_zero];ring
    have hl_deriv:lift_sh.derivative=Q_sh+Polynomial.X*Q_sh.derivative:=by
     rw[hlift_eq,Polynomial.derivative_add,Polynomial.derivative_C,zero_add,
      Polynomial.derivative_mul,Polynomial.derivative_X,one_mul]
    have hl_hasse2:hasse2 lift_sh=Q_sh.derivative+Polynomial.X*hasse2 Q_sh:=by
     rw[hlift_eq,kdJ,kdH,zero_add,kdL,Polynomial.derivative_X,
      kdI,one_mul,zero_mul,add_zero];ring
    change Φ (fuv Polynomial.X (Polynomial.C res) (MvPolynomial.X j)) =
     fuv H_sh lift_sh (MvPolynomial.X j)
    fin_cases j
    · change Φ (fuv Polynomial.X (Polynomial.C res) (MvPolynomial.X 0)) =
       fuv H_sh lift_sh (MvPolynomial.X 0)
      have h1:fuv Polynomial.X (Polynomial.C res) (MvPolynomial.X 0) =
        MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C res):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X']
       simp[Polynomial.map_X]
      have h2:fuv H_sh lift_sh (MvPolynomial.X 0) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 0+MvPolynomial.C lift_sh:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hΦ_C,hΦ_C,hΦ_X0,hH_F,hlift_eq,map_add MvPolynomial.C,
       map_mul MvPolynomial.C,map_mul MvPolynomial.C];ring
    · change Φ (fuv Polynomial.X (Polynomial.C res) (MvPolynomial.X 1)) =
       fuv H_sh lift_sh (MvPolynomial.X 1)
      have h1:fuv Polynomial.X (Polynomial.C res) (MvPolynomial.X 1) =
        MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X']
       simp[Polynomial.map_X,Polynomial.derivative_X,Polynomial.derivative_C]
      have h2:fuv H_sh lift_sh (MvPolynomial.X 1) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 1 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 0+MvPolynomial.C lift_sh.derivative:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hΦ_C,hΦ_X1,hΦ_X0,hH_deriv,hH_F,hl_deriv]
      simp only[map_add MvPolynomial.C,map_mul MvPolynomial.C];ring
    · change Φ (fuv Polynomial.X (Polynomial.C res) (MvPolynomial.X 2)) =
       fuv H_sh lift_sh (MvPolynomial.X 2)
      have h1:fuv Polynomial.X (Polynomial.C res) (MvPolynomial.X 2) =
        MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X']
       simp[Polynomial.map_X,Polynomial.derivative_X,kdI,kdH]
      have h2:fuv H_sh lift_sh (MvPolynomial.X 2) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 2 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 1 +
         MvPolynomial.C (hasse2 (H_sh.map inc))*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift_sh):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hΦ_C,hΦ_X2,hΦ_X1,hH_deriv,hH_hasse2,hH_F,hl_hasse2]
      simp only[map_add MvPolynomial.C,map_mul MvPolynomial.C];ring
 have hdvd_sh:(MvPolynomial.C (Polynomial.X^Lpole:Polynomial (kbN F)):ftH (kbN F)) ∣
   fuv H_sh lift_sh (kf4 α Q):=by
  have h1:=map_dvd Φ.toRingHom hker
  have hΦ_Xpow:Φ.toRingHom (MvPolynomial.C (Polynomial.X^Lpole))=MvPolynomial.C (Polynomial.X^Lpole):=
   Φ.commutes _
  rw[hΦ_Xpow] at h1
  change _∣(Φ.toRingHom.comp (fuv Polynomial.X (Polynomial.C res)).toRingHom) (kf4 α Q) at h1
  rw[hΦ_comp] at h1
  exact h1
 let unshift:ftH (kbN F) →+* ftH (kbN F):=
  MvPolynomial.map (Polynomial.taylorAlgHom (R:=kbN F) (-(inc α))).toRingHom
 have hunshift_comp:unshift.comp ((fuv H_sh lift_sh).toRingHom.comp (kf4 α).toRingHom) =
   (fuv H_g lift_g).toRingHom:=by
  have htay_deriv (f:Polynomial (kbN F)) (a:kbN F):
    (Polynomial.taylor a f).derivative=Polynomial.taylor a f.derivative:=by
   rw[mvw,mvw,Polynomial.derivative_comp,
    Polynomial.derivative_add,Polynomial.derivative_X,Polynomial.derivative_C,add_zero,one_mul]
  have htay_hasse2 (f:Polynomial (kbN F)) (a:kbN F):
    hasse2 (Polynomial.taylor a f)=Polynomial.taylor a (hasse2 f):=by
   have hpow:∀n:ℕ,hasse2 ((Polynomial.X+Polynomial.C a)^n) =
     Polynomial.taylor a (hasse2 (Polynomial.X^n)):=by
    intro n
    induction n with
    | zero=>
     rw[pow_zero,pow_zero,show(1:Polynomial (kbN F))=Polynomial.C 1 from (map_one _).symm,
      kdH,map_zero]
    | succ k ih=>
     rw[pow_succ,kdL,ih,Polynomial.derivative_pow,Polynomial.derivative_add,
      Polynomial.derivative_X,Polynomial.derivative_C,add_zero,mul_one,
      show hasse2 (Polynomial.X+Polynomial.C a)=0 from by rw[kdJ,kdI,kdH,add_zero],
      mul_zero,zero_add]
     rw[pow_succ,kdL,kdI,mul_zero,zero_add,Polynomial.derivative_X,mul_one,
      Polynomial.derivative_pow,Polynomial.derivative_X,mul_one]
     simp only[←Polynomial.taylorAlgHom_apply,map_add,map_mul,map_pow,map_one]
     simp only[Polynomial.taylorAlgHom_apply,Polynomial.taylor_X,Polynomial.taylor_C];ring
   induction f using Polynomial.induction_on' with
   | add f1 f2 h1 h2=>simp only[map_add,kdJ,h1,h2]
   | monomial k c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial, ←Polynomial.taylorAlgHom_apply,map_mul,map_pow,
     Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,
     Polynomial.taylor_X,kdL,kdH,Polynomial.derivative_C,zero_mul,zero_mul,
     add_zero,add_zero,kdL,kdH,Polynomial.derivative_C,zero_mul,zero_mul,
     add_zero,add_zero, ←Polynomial.taylorAlgHom_apply,map_mul,
     Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,hpow k]
  have hH_un:Polynomial.taylor (-(inc α)) (H_sh.map inc)=H_g.map inc:=by
   have hmap_tay:H_sh.map inc=Polynomial.taylor (inc α) (H_g.map inc):=by
    dsimp only[H_sh]
    rw[mvw,mvw,Polynomial.map_comp,
     Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
   rw[hmap_tay,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
  have hlift_un:Polynomial.taylor (-(inc α)) lift_sh=lift_g:=by
   rw[Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
  have hun_C (p:Polynomial (kbN F)):
    unshift (MvPolynomial.C p)=MvPolynomial.C (Polynomial.taylor (-(inc α)) p):=by
   dsimp only[unshift]
   rw[MvPolynomial.map_C]
   apply congrArg MvPolynomial.C
   change Polynomial.taylorAlgHom (-(inc α)) p=_
   rw[Polynomial.taylorAlgHom_apply]
  have hun_X (j:Fin 3):unshift (MvPolynomial.X j)=MvPolynomial.X j:=
   MvPolynomial.map_X _ _
  apply MvPolynomial.ringHom_ext
  · intro p
    have hsh:kf4 α (MvPolynomial.C p)=MvPolynomial.C (Polynomial.taylor (MvPolynomial.C α) p):=by
     simp[kf4,Polynomial.taylorAlgHom_apply]
    have hf1:fuv H_sh lift_sh (MvPolynomial.C (Polynomial.taylor (MvPolynomial.C α) p)) =
      MvPolynomial.C ((Polynomial.taylor (MvPolynomial.C α) p).map (algebraMap (Seed F) (kbN F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    have hf2:fuv H_g lift_g (MvPolynomial.C p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (kbN F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    change unshift (fuv H_sh lift_sh (kf4 α (MvPolynomial.C p))) =
     fuv H_g lift_g (MvPolynomial.C p)
    rw[hsh,hf1,hf2,hun_C]
    apply congrArg MvPolynomial.C
    have hmap_tay:(Polynomial.taylor (MvPolynomial.C α) p).map (algebraMap (Seed F) (kbN F)) =
      Polynomial.taylor (inc α) (p.map (algebraMap (Seed F) (kbN F))):=by
     rw[mvw,mvw,Polynomial.map_comp,
      Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
     congr 2
    rw[hmap_tay,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
  · intro j
    have hshX:kf4 α (MvPolynomial.X j)=MvPolynomial.X j:=MvPolynomial.map_X _ _
    change unshift (fuv H_sh lift_sh (kf4 α (MvPolynomial.X j))) =
     fuv H_g lift_g (MvPolynomial.X j)
    rw[hshX]
    fin_cases j
    · change unshift (fuv H_sh lift_sh (MvPolynomial.X 0)) =
       fuv H_g lift_g (MvPolynomial.X 0)
      have h1:fuv H_sh lift_sh (MvPolynomial.X 0) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 0+MvPolynomial.C lift_sh:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      have h2:fuv H_g lift_g (MvPolynomial.X 0) =
        MvPolynomial.C (H_g.map inc)*MvPolynomial.X 0+MvPolynomial.C lift_g:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hun_C,hun_C,hun_X,hH_un,hlift_un]
    · change unshift (fuv H_sh lift_sh (MvPolynomial.X 1)) =
       fuv H_g lift_g (MvPolynomial.X 1)
      have h1:fuv H_sh lift_sh (MvPolynomial.X 1) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 1 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 0+MvPolynomial.C lift_sh.derivative:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      have h2:fuv H_g lift_g (MvPolynomial.X 1) =
        MvPolynomial.C (H_g.map inc)*MvPolynomial.X 1 +
         MvPolynomial.C (H_g.map inc).derivative*MvPolynomial.X 0+MvPolynomial.C lift_g.derivative:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_add,map_mul,map_mul,hun_C,hun_C,hun_C,hun_X,hun_X,
       ←htay_deriv, ←htay_deriv,hH_un,hlift_un]
    · change unshift (fuv H_sh lift_sh (MvPolynomial.X 2)) =
       fuv H_g lift_g (MvPolynomial.X 2)
      have h1:fuv H_sh lift_sh (MvPolynomial.X 2) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 2 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 1 +
         MvPolynomial.C (hasse2 (H_sh.map inc))*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift_sh):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      have h2:fuv H_g lift_g (MvPolynomial.X 2) =
        MvPolynomial.C (H_g.map inc)*MvPolynomial.X 2 +
         MvPolynomial.C (H_g.map inc).derivative*MvPolynomial.X 1 +
         MvPolynomial.C (hasse2 (H_g.map inc))*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift_g):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_add,map_add,map_mul,map_mul,map_mul,hun_C,hun_C,hun_C,
       hun_C,hun_X,hun_X,hun_X, ←htay_deriv, ←htay_hasse2, ←htay_hasse2,hH_un,hlift_un]
 have hfinal:=map_dvd unshift hdvd_sh
 have hun_Xpow:unshift (MvPolynomial.C (Polynomial.X^Lpole:Polynomial (kbN F))) =
   MvPolynomial.C ((Polynomial.X-Polynomial.C (inc α))^Lpole):=by
  dsimp only[unshift]
  rw[MvPolynomial.map_C]
  apply congrArg MvPolynomial.C
  change (Polynomial.taylorAlgHom (R:=kbN F) (-(inc α))) (Polynomial.X^Lpole)=_
  rw[map_pow,Polynomial.taylorAlgHom_apply,Polynomial.taylor_X,map_neg,sub_eq_add_neg]
 rw[hun_Xpow] at hfinal
 change _∣(unshift.comp ((fuv H_sh lift_sh).toRingHom.comp (kf4 α).toRingHom)) Q at hfinal
 rw[hunshift_comp] at hfinal
 exact hfinal
lemma kdw{h:ℕ}(hlo:0<h)(hhi:h<K1.p)
  (D:dZ0 h)(i:Fin 2):
  ∃α:Fin h→kbC,Function.Injective α ∧
   kdv D i= ∏t:Fin h,(Polynomial.X-Polynomial.C (α t)) ∧
   ∀t:Fin h,(kdv D i).eval (α t)=0:=by
 classical
 let H:=kdv D i
 have hmonic:H.Monic:=(keR hlo D i).monic.map _
 have hdeg:H.natDegree=h:=
  ((keR hlo D i).monic.natDegree_map _).trans (keR hlo D i).natDegree_eq
 have hsep:H.Separable:=by
  apply(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed kbC kbC H H.derivative).mpr
  intro α
  by_cases he:H.eval α=0
  · exact Or.inr (kcP hlo hhi D i he)
  · exact Or.inl (by simpa using he)
 let s:=H.roots.toFinset
 have hcard:Fintype.card s=h:=by
  rw[Fintype.card_coe,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
   ←(IsAlgClosed.splits H).natDegree_eq_card_roots,hdeg]
 let e:Fin h ≃ s:=(Fintype.equivFinOfCardEq hcard).symm
 let α:Fin h→kbC:=fun t=>(e t).val
 have hroot (t:Fin h):H.eval (α t)=0:=
  (Polynomial.mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp (e t).property)
 refine⟨α,Subtype.val_injective.comp e.injective, ?_,hroot⟩
 rw[e.prod_comp (fun x=>Polynomial.X-Polynomial.C x.val)]
 rw[Finset.prod_coe_sort s (fun x=>Polynomial.X-Polynomial.C x)]
 have hs:s.val=H.roots:=(Multiset.toFinset_val _).trans (Polynomial.nodup_roots hsep).dedup
 simpa only[Finset.prod,hs] using (IsAlgClosed.splits H).eq_prod_roots_of_monic hmonic
lemma kdy{h:ℕ}(hlo:0<h)(D:dZ0 h)(Crt:dZR D)
  (i:Fin 2)(α:kbC)
  (hr:(kdv D i).eval α=0)
  (hb:((D.constant i).map kcC).eval α≠0):
  (liftAt genericPoint (kb6 hlo D Crt i).num (kb6 hlo D Crt i).den).eval
    (algebraMap kbC (kbN kbC) α) =
   residue i (-((D.offset i).map kcC).eval α)
    (((D.constant i).map kcC).eval α)
    (((D.slope i).map kcC).eval α):=by
 let B:∀j:Fin 2,kbA D Crt j:=fun j=>kb6 hlo D Crt j
 have hsum:=kdx B i α hr hb
 rw[kgz _ i,Polynomial.eval_add] at hsum
 have hoth0:(liftAt genericPoint (B (ke9 i)).num (B (ke9 i)).den).eval
   (algebraMap kbC (kbN kbC) α)=0:=by
  let ev:=Polynomial.eval₂RingHom (kfU genericPoint)
   (algebraMap kbC (kbN kbC) α)
  have hcomp:(kfU genericPoint).comp MvPolynomial.C =
    (algebraMap kbC (kbN kbC)).comp genericPoint:=by
   apply RingHom.ext;intro x
   simp only[RingHom.comp_apply,kfU,MvPolynomial.map_C]
   rw[IsScalarTower.algebraMap_apply kbC (Seed kbC) (kbN kbC),
    MvPolynomial.algebraMap_eq]
  have hzero:ev (kbF.l4G D i)=0:=by
   change ((keQ D i).map MvPolynomial.C).eval₂ (kfU genericPoint) _=0
   rw[←Polynomial.eval_map,Polynomial.map_map,hcomp, ←Polynomial.map_map,
    Polynomial.eval_map_apply,hr,map_zero]
  have hnot:ev (B (ke9 i)).num=0:=by
   have he:=map_dvd ev (B (ke9 i)).l50
   rw[other_invol,hzero,zero_dvd_iff] at he;exact he
  rw[liftAt,Polynomial.smul_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_map]
  change _*ev (B (ke9 i)).num=0
  rw[hnot,mul_zero]
 simpa[B,hoth0] using hsum
set_option maxSynthPendingDepth 16 in
private lemma kee{F:Type} [Field F]
  {V W:Type*} [AddCommGroup V][Module F V][AddCommGroup W][Module F W]
  [Module.Finite F V][Module.Finite F W]
  (f:V →ₗ[F] W)(hinj:Function.Injective f)(hdim:Module.finrank F V=Module.finrank F W):
  Function.Bijective f:=
 ⟨hinj,LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj⟩
set_option maxSynthPendingDepth 16 in
private lemma kdk{F:Type} [Field F]{m n:ℕ}(A:Matrix (Fin m) (Fin n) F):
  A.rank+Module.finrank F (LinearMap.ker A.mulVecLin)=n:=by
 have h:=A.mulVecLin.finrank_range_add_finrank_ker
 rw[Module.finrank_fin_fun] at h
 exact h
set_option maxSynthPendingDepth 16 in
theorem mvs
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : dZ0 h) (Crt : dZR D)
    (i : Fin 2) (B Lpole Dcap w t u g K_low : ℕ)
    (hK : ∀ (a b c' : kbC), b ≠ 0 →
      K_low ≤ Module.finrank kbC (mvg kbC i B Lpole Dcap w t u g a b c')) :
    Module.finrank L (kbP L i B (h * Lpole) Dcap w t u) ≤
      h * ((B + 1) * Lpole * fup Dcap w t u - K_low) +
      Module.finrank L
        (kbP L i B (h * Lpole) Dcap w t u ⊓
          mvq Crt i Lpole g : Submodule L dZ1) := by
  classical
  have hoth_ne : ke9 i ≠ i := by fin_cases i <;> decide
  let BL : kbA D Crt i := kb6 hlo D Crt i
  let H_param : Polynomial Parameter := keQ D i
  let H_seed : Polynomial (Seed Parameter) := H_param.map MvPolynomial.C
  have hH_seed_monic : (H_seed ^ Lpole).Monic :=
    (((keR hlo D i).monic).map MvPolynomial.C).pow Lpole
  let BasisIdx : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ) :=
    (khd Dcap w t u) ×ˢ ((Finset.range (h * Lpole)) ×ˢ (Finset.range (B + 1)))
  let basisParam (col : BasisIdx) : kbT Parameter :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : Parameter)))
  let basisField (F : Type) [Field F] (col : BasisIdx) : kbT F :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : F)))
  have hmap_basis (F : Type) [Field F] (φ : Parameter →+* F) (col : BasisIdx) :
      kel φ (basisParam col) = basisField F col := by
    simp [kel, basisParam, basisField]
  let outParam (r : Fin (g + 1)) (col : BasisIdx) : kbT Parameter :=
    keK (H_seed ^ Lpole) (kcm Dcap H_seed BL.num BL.den (kge i r.1 (basisParam col)))
  let RowIdx : Finset (Fin (g + 1) × (Fin 3 →₀ ℕ) × ℕ × Exponent) :=
    Finset.univ.biUnion fun r : Fin (g + 1) =>
      Finset.univ.biUnion fun col : BasisIdx =>
        (outParam r col).support.biUnion fun e =>
          ((outParam r col).coeff e).support.biUnion fun a =>
            (((outParam r col).coeff e).coeff a).support.image fun s => (r, e, a, s)
  let eCol : BasisIdx ≃ Fin BasisIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe BasisIdx)
  let eRow : RowIdx ≃ Fin RowIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe RowIdx)
  let M : Matrix (Fin RowIdx.card) (Fin BasisIdx.card) Parameter :=
    Matrix.of fun row col =>
      let r0 := (eRow.symm row).1
      kgb (outParam r0.1 (eCol.symm col)) r0.2.1 r0.2.2.1 r0.2.2.2
  have hker_iff (F : Type) [Field F] (φ : Parameter →+* F) (hden : MvPolynomial.map φ BL.den ≠ 0)
      (v : Fin BasisIdx.card → F) :
      (M.map φ).mulVecLin v = 0 ↔
        ∀ r ≤ g,
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole) : ftH (kbN F)) ∣
            fuv (H_param.map φ) (liftAt φ BL.num BL.den)
              (kgd i r (∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col))) := by
    set P_F : kbT F := ∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col)
    set H_F : Polynomial (Seed F) := H_seed.map (MvPolynomial.map φ)
    have hH_F_monic : (H_F ^ Lpole).Monic := by
      have hm := hH_seed_monic.map (MvPolynomial.map φ)
      rwa [Polynomial.map_pow] at hm
    have hmulVec_iff : (M.map φ).mulVecLin v = 0 ↔
        ∀ r : Fin (g + 1),
          ∑ col : Fin BasisIdx.card, v col • kel φ (outParam r (eCol.symm col)) = 0 := by
      constructor
      · intro hv r
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
        change kgb (∑ col, v col • kel φ (outParam r (eCol.symm col))) e a s = 0
        simp only [kgb, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hmem : (r, e, a, s) ∈ RowIdx
        · have hrow := congrFun hv (eRow ⟨(r, e, a, s), hmem⟩)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Pi.zero_apply, M, Matrix.of_apply, Equiv.symm_apply_apply] at hrow
          rw [← hrow]
          apply Finset.sum_congr rfl; intro col _
          change v col * kgb (kel φ (outParam r (eCol.symm col))) e a s =
            φ (kgb (outParam r (eCol.symm col)) e a s) * v col
          rw [kcr]; ring
        · apply Finset.sum_eq_zero; intro col _
          have h0 : kgb (outParam r (eCol.symm col)) e a s = 0 := by
            by_contra hnz
            apply hmem
            simp only [RowIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            refine ⟨r, eCol.symm col, e, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [kgb, h]),
              a, Polynomial.mem_support_iff.mpr fun h => hnz (by simp [kgb, h]),
              s, MvPolynomial.mem_support_iff.mpr hnz, rfl⟩
          rw [show (((kel φ (outParam r (eCol.symm col))).coeff e).coeff a).coeff s =
              kgb (kel φ (outParam r (eCol.symm col))) e a s from rfl,
            kcr, h0, map_zero, mul_zero]
      · intro hsum
        funext row
        have hval := congrArg (fun X0 : kbT F =>
          kgb X0 (eRow.symm row).1.2.1 (eRow.symm row).1.2.2.1 (eRow.symm row).1.2.2.2)
          (hsum (eRow.symm row).1.1)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Pi.zero_apply, M, Matrix.of_apply]
        simp only [kgb, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : kbT F).coeff _).coeff _).coeff _ = 0 from by simp] at hval
        rw [← hval]
        apply Finset.sum_congr rfl; intro col _
        change φ (kgb (outParam (eRow.symm row).1.1 (eCol.symm col)) _ _ _) * v col =
          v col * kgb (kel φ (outParam (eRow.symm row).1.1 (eCol.symm col))) _ _ _
        rw [kcr]; ring
    rw [hmulVec_iff]
    have hstep (r : Fin (g + 1)) :
        (∑ col : Fin BasisIdx.card, v col • kel φ (outParam r (eCol.symm col)) = 0) ↔
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole) : ftH (kbN F)) ∣
            fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F) := by
      let toJet : kbT F →+* ftH (kbN F) :=
        MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F)))
      have htoJet_inj : Function.Injective toJet :=
        MvPolynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective (Seed F) (kbN F)))
      have hH_jet : (H_F ^ Lpole).map (algebraMap (Seed F) (kbN F)) =
          ((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole := by
        rw [Polynomial.map_pow]
        congr 1
        simp only [H_F, H_seed, Polynomial.map_map]
        apply congrArg (fun ψ : Parameter →+* kbN F => H_param.map ψ)
        apply RingHom.ext; intro x
        simp only [RingHom.comp_apply, MvPolynomial.map_C]
        rw [IsScalarTower.algebraMap_apply F (Seed F) (kbN F), MvPolynomial.algebraMap_eq]
      have hterm_jet (col : Fin BasisIdx.card) :
          toJet (kel φ (kcm Dcap H_seed BL.num BL.den
              (kge i r.1 (basisParam (eCol.symm col))))) =
            MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) *
              fuv (H_param.map φ) (liftAt φ BL.num BL.den)
                (kgd i r.1 (basisField F (eCol.symm col))) := by
        have hcomp : toJet.comp (kel φ) = MvPolynomial.map (Polynomial.mapRingHom (kfU φ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            simp only [RingHom.comp_apply, toJet, kel, MvPolynomial.map_C,
              Polynomial.coe_mapRingHom, Polynomial.map_map]; rfl
          · intro j; simp [toJet, kel]
        rw [← RingHom.comp_apply, hcomp, kem φ Dcap H_param BL.num BL.den hden]
        · rw [keo, hmap_basis, kgf]
        · intro e he
          have hmem := (eCol.symm col).2
          simp only [BasisIdx, Finset.mem_product, kes, ftm] at hmem
          by_cases heq : e = (eCol.symm col).1.1
          · subst heq; exact hmem.1.1
          · exfalso
            have h0 : (kge i r.1 (basisParam (eCol.symm col))).coeff e = 0 := by
              apply Polynomial.ext; intro a
              rw [kcv]
              have : (basisParam (eCol.symm col)).coeff e = 0 := by
                simp [basisParam, MvPolynomial.coeff_monomial, Ne.symm heq]
              rw [this, Polynomial.coeff_zero, map_zero]
            exact MvPolynomial.mem_support_iff.mp he h0
      have hsum_mod :
          ∑ col : Fin BasisIdx.card, v col • kel φ (outParam r (eCol.symm col)) =
            keK (H_F ^ Lpole)
              (∑ col : Fin BasisIdx.card,
                v col • kel φ (kcm Dcap H_seed BL.num BL.den
                  (kge i r.1 (basisParam (eCol.symm col))))) := by
        have hmod_sum : ∀ (S : Finset (Fin BasisIdx.card)) (f : Fin BasisIdx.card → kbT F),
            keK (H_F ^ Lpole) (∑ x ∈ S, f x) = ∑ x ∈ S, keK (H_F ^ Lpole) (f x) := by
          intro S f; induction S using Finset.induction_on with
          | empty => simp [keK]
          | insert x S hx ih => rw [Finset.sum_insert hx, keL _ hH_F_monic, ih, Finset.sum_insert hx]
        rw [hmod_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [keM _ hH_F_monic]
        congr 1
        dsimp only [outParam]
        rw [ken φ (H_seed ^ Lpole) hH_seed_monic, Polynomial.map_pow]
      set W_F : kbT F :=
        ∑ col : Fin BasisIdx.card,
          v col • kel φ (kcm Dcap H_seed BL.num BL.den
            (kge i r.1 (basisParam (eCol.symm col))))
      have hW_jet : toJet W_F =
          MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) *
            fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F) := by
        have hsmul_toJet (c : F) (X0 : kbT F) : toJet (c • X0) = c • toJet X0 := by
          apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
          simp only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
            MvPolynomial.coeff_smul, Polynomial.coeff_smul]
          rw [MvPolynomial.smul_eq_C_mul, map_mul, Algebra.smul_def]
          congr 1
        dsimp only [W_F, P_F]
        rw [map_sum, map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [hsmul_toJet, hterm_jet, map_smul, map_smul, mul_smul_comm]
      rw [hsum_mod]
      have hdF_ne : kfU φ BL.den ^ Dcap ≠ 0 :=
        pow_ne_zero Dcap (kfV φ hden)
      constructor
      · intro hmod0
        have hdvd_W : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole) :
            ftH (kbN F)) ∣ toJet W_F := by
          have hcoeff : ∀ e, ((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole ∣ (toJet W_F).coeff e := by
            intro e
            have he0 : W_F.coeff e %ₘ (H_F ^ Lpole) = 0 := by
              have := congrArg (fun X0 : kbT F => X0.coeff e) hmod0
              rwa [kcs _ hH_F_monic, AddMonoidAlgebra.coeff_zero] at this
            have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hH_F_monic).mp he0
            have hm := map_dvd (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F))) hd
            simpa only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, hH_jet] using hm
          let Hp := ((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole
          have hHp_monic : Hp.Monic := (((keR hlo D i).monic.map φ).map _).pow Lpole
          refine ⟨∑ e ∈ (toJet W_F).support, MvPolynomial.monomial e ((toJet W_F).coeff e /ₘ Hp), ?_⟩
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with he
          · have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr (hcoeff e)
            have hdiv := Polynomial.modByMonic_add_div ((toJet W_F).coeff e) Hp
            rw [hrem, zero_add] at hdiv; exact hdiv.symm
          · simp [show (toJet W_F).coeff e = 0 by simpa using he]
        rw [hW_jet] at hdvd_W
        obtain ⟨Q0, hQ0⟩ := hdvd_W
        refine ⟨MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) * Q0, ?_⟩
        have hmul := congrArg (fun X0 : ftH (kbN F) =>
          MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) * X0) hQ0
        have hinv : (MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) : ftH (kbN F)) *
            MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) = 1 := by
          rw [← map_mul MvPolynomial.C, ← map_mul Polynomial.C, inv_mul_cancel₀ hdF_ne, map_one, map_one]
        calc fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F)
            = 1 * fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F) := (one_mul _).symm
          _ = MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) *
                  fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F)) := by
              rw [← mul_assoc, hinv]
          _ = MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole) * Q0) := hmul
          _ = _ := by ring
      · intro hdvd
        apply MvPolynomial.ext; intro e
        rw [kcs _ hH_F_monic, show (0 : kbT F).coeff e = 0 from by simp]
        apply Polynomial.map_injective (algebraMap (Seed F) (kbN F))
          (IsFractionRing.injective (Seed F) (kbN F))
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hH_F_monic, hH_jet]
        have hHp_monic : (((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole).Monic :=
          (((keR hlo D i).monic.map φ).map _).pow Lpole
        apply (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr
        have hd2 : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ Lpole) :
            ftH (kbN F)) ∣ toJet W_F := by
          rw [hW_jet]; exact dvd_mul_of_dvd_right hdvd _
        obtain ⟨Q0, hQ0⟩ := hd2
        have hc := congrArg (fun X0 : ftH (kbN F) => X0.coeff e) hQ0
        rw [MvPolynomial.coeff_C_mul] at hc
        change ((toJet W_F).coeff e) = _ at hc
        change _ ∣ (toJet W_F).coeff e
        rw [hc]; exact dvd_mul_right _ _
    constructor
    · intro h r hr; exact (hstep ⟨r, by omega⟩).mp (h ⟨r, by omega⟩)
    · intro h r; exact (hstep r).mpr (h r.1 (by omega))
  let toSlice (F : Type) [Field F] : (Fin BasisIdx.card → F) →ₗ[F] kbP F i B (h * Lpole) Dcap w t u :=
    { toFun := fun v => ⟨∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col), by
        refine Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ ?_
        intro e a s hne
        have hx := (eCol.symm col).2
        simp only [BasisIdx, Finset.mem_product, kes, Finset.mem_range] at hx
        simp only [kgb, basisField, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h1
        · subst h1
          rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
          split_ifs at hne with h2
          · subst h2
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with h3
            · subst h3; exact ⟨hx.1, hx.2.1, by simp; omega, Finsupp.single_eq_of_ne hoth_ne⟩
            · exact (hne rfl).elim
          · simp at hne
        · simp at hne⟩
      map_add' := fun v1 v2 => by
        apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext; simp [Finset.smul_sum, smul_smul] }
  have htoSlice_inj (F : Type) [Field F] : Function.Injective (toSlice F) := by
    intro v1 v2 hv
    funext col
    have hval := congrArg (fun P : kbP F i B (h * Lpole) Dcap w t u =>
      kgb P.1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
        (Finsupp.single i (eCol.symm col).1.2.2)) hv
    have hcoeff (v : Fin BasisIdx.card → F) :
        kgb (toSlice F v).1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
          (Finsupp.single i (eCol.symm col).1.2.2) = v col := by
      simp only [toSlice, LinearMap.coe_mk, AddHom.coe_mk, kgb, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single col]
      · simp [basisField]
      · intro col' _ hne
        by_cases h1 : (eCol.symm col').1.1 = (eCol.symm col).1.1
        · by_cases h2 : (eCol.symm col').1.2.1 = (eCol.symm col).1.2.1
          · have h3 : Finsupp.single i (eCol.symm col').1.2.2 ≠ Finsupp.single i (eCol.symm col).1.2.2 := by
              intro heq
              have h3' := congrArg (fun f : Exponent => f i) heq
              simp only [Finsupp.single_eq_same] at h3'
              exact hne (eCol.symm.injective (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3'))))
            simp [basisField, h1, h2, h3]
          · simp [basisField, h1, h2]
        · simp [basisField, h1]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hcoeff v1, hcoeff v2] at hval; exact hval
  have hBasis_card : BasisIdx.card = (B + 1) * (h * Lpole) * fup Dcap w t u := by
    simp only [BasisIdx, Finset.card_product, kce, Finset.card_range]; ring
  have htoSlice_bij (F : Type) [Field F] : Function.Bijective (toSlice F) := by
    haveI : Module.Finite F (kbP F i B (h * Lpole) Dcap w t u) :=
      (fuo F i B (h * Lpole) Dcap w t u).1
    refine ⟨htoSlice_inj F, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (htoSlice_inj F), Module.finrank_fin_fun,
      (fuo F i B (h * Lpole) Dcap w t u).2, hBasis_card]
  have hspec_ker : Module.finrank L (LinearMap.ker (M.map kgn).mulVecLin) ≤
      Module.finrank L (kbP L i B (h * Lpole) Dcap w t u ⊓
        mvq Crt i Lpole g : Submodule L dZ1) := by
    haveI : Module.Finite L (kbP L i B (h * Lpole) Dcap w t u) :=
      (fuo L i B (h * Lpole) Dcap w t u).1
    haveI : Module.Finite L (kbP L i B (h * Lpole) Dcap w t u ⊓
        mvq Crt i Lpole g : Submodule L dZ1) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let incl : LinearMap.ker (M.map kgn).mulVecLin →ₗ[L]
        (kbP L i B (h * Lpole) Dcap w t u ⊓
          mvq Crt i Lpole g : Submodule L dZ1) :=
      { toFun := fun v => ⟨(toSlice L v.1).1, (toSlice L v.1).2, fun r hr => by
          have hv := (hker_iff L kgn BL.kgl v.1).mp (LinearMap.mem_ker.mp v.2) r hr
          rw [keS, BL.kgm, ← kgg] at hv
          exact hv⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change (toSlice L (x.1 + y.1)).1 = (toSlice L x.1).1 + (toSlice L y.1).1
          rw [map_add]; rfl
        map_smul' := fun c x => by
          apply Subtype.ext
          change (toSlice L (c • x.1)).1 = c • (toSlice L x.1).1
          rw [map_smul]; rfl }
    have hinj : Function.Injective incl := fun x y hxy =>
      Subtype.ext (htoSlice_inj L (Subtype.ext (congrArg
        (fun z : (kbP L i B (h * Lpole) Dcap w t u ⊓
          mvq Crt i Lpole g : Submodule L dZ1) => (z : dZ1)) hxy)))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hgen_ker : h * K_low ≤
      Module.finrank kbC (LinearMap.ker (M.map genericPoint).mulVecLin) := by
    obtain ⟨α, hα_inj, hα_prod, hα_root⟩ := kdw hlo hhi D i
    let crtMap : kbP kbC i B (h * Lpole) Dcap w t u →ₗ[kbC]
        (Fin h → kbP kbC i B Lpole Dcap w t u) :=
      LinearMap.pi fun t_idx =>
        { toFun := fun P => ⟨keN Lpole (kf4 (α t_idx) P.1), fun e a s hnz => by
            simp only [kgb, kct] at hnz
            split_ifs at hnz with hlt
            ·
              have hne_coeff : (((kf4 (α t_idx) P.1).coeff e).coeff a).coeff s ≠ 0 := hnz
              have hP_supp : ftm Dcap w t u e ∧ s i ≤ B ∧ s (ke9 i) = 0 := by
                have hP_e : ∃ b, kgb P.1 e b s ≠ 0 := by
                  by_contra h0; push Not at h0
                  apply hne_coeff
                  have hzero : ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff a).coeff s = 0 := by
                    rw [(P.1.coeff e).as_sum_support, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
                    apply Finset.sum_eq_zero; intro b _
                    have hmon : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b ((P.1.coeff e).coeff b)) =
                        Polynomial.C ((P.1.coeff e).coeff b) * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                        map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                        Polynomial.taylor_C, Polynomial.taylor_X]
                    rw [hmon, Polynomial.coeff_C_mul]
                    have hc_const : ∃ c0 : kbC,
                        (((Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx) : Seed kbC)) ^ b).coeff a) =
                          MvPolynomial.C c0 := by
                      rw [add_pow, Polynomial.finsetSum_coeff]
                      by_cases hab : a ≤ b
                      · refine ⟨(b.choose a : kbC) * (α t_idx) ^ (b - a), ?_⟩
                        rw [Finset.sum_eq_single a]
                        · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                            ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C]; ring_nf
                        · intro j _ hja
                          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul']
                          split_ifs with hja'
                          · rw [Polynomial.coeff_C, if_neg (by omega)]
                          · rfl
                        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                      · refine ⟨0, ?_⟩
                        rw [map_zero]; apply Finset.sum_eq_zero; intro j hj
                        rw [Finset.mem_range] at hj
                        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                          Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                    obtain ⟨c0, hc0⟩ := hc_const
                    rw [hc0, mul_comm, MvPolynomial.coeff_C_mul, show ((P.1.coeff e).coeff b).coeff s = 0 from h0 b, mul_zero]
                  exact hzero
                obtain ⟨b, hb⟩ := hP_e
                have hp := P.2 e b s hb
                exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
              exact ⟨hP_supp.1, hlt, hP_supp.2.1, hP_supp.2.2⟩
            · simp at hnz⟩
          map_add' := fun P Q => by apply Subtype.ext; simp [map_add]
          map_smul' := fun c P => by apply Subtype.ext; simp [map_smul] }
    have hcrt_inj : Function.Injective crtMap := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply Subtype.ext
      apply MvPolynomial.ext; intro e
      apply Polynomial.ext; intro a
      apply MvPolynomial.ext; intro s
      change kgb P.1 e a s = 0
      let f : Polynomial kbC := (P.1.coeff e).map (MvPolynomial.eval₂Hom (RingHom.id kbC) fun _ => 0)
      let coeffS : Polynomial (Seed kbC) →ₗ[kbC] Polynomial kbC :=
        { toFun := fun q => ∑ b ∈ q.support, Polynomial.monomial b ((q.coeff b).coeff s)
          map_add' := fun q1 q2 => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_add]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q1.support <;> by_cases h2 : b ∈ q2.support <;> by_cases h12 : b ∈ (q1 + q2).support <;>
              simp_all [Polynomial.notMem_support_iff]
            have h0 := congrArg (fun p : Seed kbC => p.coeff s) h12
            simpa [MvPolynomial.coeff_add] using h0.symm
          map_smul' := fun c q => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
              Polynomial.coeff_smul, RingHom.id_apply, smul_eq_mul]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q.support <;> by_cases h2 : b ∈ (c • q).support <;>
              simp_all [Polynomial.notMem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] }
      have hcoeffS_coeff (q : Polynomial (Seed kbC)) (b : ℕ) :
          (coeffS q).coeff b = (q.coeff b).coeff s := by
        simp only [coeffS, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw [Polynomial.notMem_support_iff.mp hb]; simp
      set q0 : Polynomial kbC := coeffS (P.1.coeff e)
      have hq0_deg : ∀ b, h * Lpole ≤ b → q0.coeff b = 0 := by
        intro b hb
        rw [hcoeffS_coeff]
        by_contra hnz
        exact not_lt_of_ge hb (P.2 e b s hnz).2.1
      have hdvd_each : ∀ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole ∣ q0 := by
        intro t_idx
        have ht0 := congrFun hP t_idx
        have hmod0 : keN Lpole (kf4 (α t_idx) P.1) = 0 := congrArg Subtype.val ht0
        have htay_q0 : ∀ k < Lpole, (Polynomial.taylor (α t_idx) q0).coeff k = 0 := by
          intro k hk
          have hck := congrArg (fun X0 : kbT kbC => ((X0.coeff e).coeff k).coeff s) hmod0
          simp only [kct, if_pos hk] at hck
          have h00 : (((0 : kbT kbC).coeff e).coeff k).coeff s = 0 := by simp
          rw [h00] at hck
          have heq : (Polynomial.taylor (α t_idx) q0).coeff k =
              ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff k).coeff s := by
            have hcoeffS_tay : coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)) =
                Polynomial.taylor (α t_idx) q0 := by
              have hmon (b : ℕ) (v : Seed kbC) :
                  coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v)) =
                    Polynomial.taylor (α t_idx) (coeffS (Polynomial.monomial b v)) := by
                apply Polynomial.ext; intro j
                rw [hcoeffS_coeff]
                have hm1 : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v) =
                    Polynomial.C v * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                have hm2 : coeffS (Polynomial.monomial b v) = Polynomial.monomial b (v.coeff s) := by
                  apply Polynomial.ext; intro l
                  rw [hcoeffS_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
                  by_cases hbl : b = l <;> simp [hbl]
                have hm3 : Polynomial.taylor (α t_idx) (Polynomial.monomial b (v.coeff s)) =
                    Polynomial.C (v.coeff s) * (Polynomial.X + Polynomial.C (α t_idx)) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                rw [hm1, hm2, hm3, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                  add_pow, add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
                by_cases hjb : j ≤ b
                · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                  · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C,
                      mul_comm v, MvPolynomial.coeff_C_mul]; ring
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
                  · simp
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
              conv_lhs => rw [(P.1.coeff e).as_sum_support, map_sum, map_sum]
              conv_rhs => rw [show q0 = coeffS (P.1.coeff e) from rfl, (P.1.coeff e).as_sum_support, map_sum, map_sum]
              exact Finset.sum_congr rfl fun b _ => hmon b _
            rw [← hcoeffS_tay, hcoeffS_coeff]
          rw [heq]; exact hck
        have hdvd_X : Polynomial.X ^ Lpole ∣ Polynomial.taylor (α t_idx) q0 := by
          rw [Polynomial.X_pow_dvd_iff]; exact htay_q0
        have h1 := map_dvd (Polynomial.taylorAlgHom (R := kbC) (-(α t_idx))).toRingHom hdvd_X
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.taylorAlgHom_apply,
          map_pow, Polynomial.taylor_X, map_neg, sub_eq_add_neg, Polynomial.taylor_taylor,
          neg_add_cancel, Polynomial.taylor_zero] using h1
      have hdvd_prod : (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole) ∣ q0 := by
        apply Finset.prod_dvd_of_coprime
        · intro t1 _ t2 _ hne
          apply IsCoprime.pow
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hα_inj h))))
        · intro t_idx _; exact hdvd_each t_idx
      have hpow_prod : ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole =
          (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx))) ^ Lpole := Finset.prod_pow _ _ _
      rw [hpow_prod, ← hα_prod] at hdvd_prod
      have hq0_zero : q0 = 0 := by
        by_contra hqne
        have hdeg_le : ((kdv D i) ^ Lpole).natDegree ≤ q0.natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd_prod hqne
        have hdeg_H : ((kdv D i) ^ Lpole).natDegree = h * Lpole := by
          rw [Polynomial.natDegree_pow, ((keR hlo D i).monic.natDegree_map _).trans
            (keR hlo D i).natDegree_eq, mul_comm]
        have hlt : q0.natDegree < h * Lpole := by
          by_contra hge; push Not at hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hqne (hq0_deg q0.natDegree hge)
        omega
      have hc := congrArg (fun f : Polynomial kbC => f.coeff a) hq0_zero
      rwa [hcoeffS_coeff, Polynomial.coeff_zero] at hc
    have hcrt_bij : Function.Bijective crtMap := by
      haveI : Module.Finite kbC (kbP kbC i B (h * Lpole) Dcap w t u) :=
        (fuo kbC i B (h * Lpole) Dcap w t u).1
      haveI : Module.Finite kbC (kbP kbC i B Lpole Dcap w t u) :=
        (fuo kbC i B Lpole Dcap w t u).1
      apply kee crtMap hcrt_inj
      rw [(fuo kbC i B (h * Lpole) Dcap w t u).2,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, (fuo kbC i B Lpole Dcap w t u).2]
      ring
    let K_at (t_idx : Fin h) : Submodule kbC (kbP kbC i B Lpole Dcap w t u) :=
      mvg kbC i B Lpole Dcap w t u g
        (-((D.offset i).map kcC).eval (α t_idx))
        (((D.constant i).map kcC).eval (α t_idx))
        (((D.slope i).map kcC).eval (α t_idx))
    let K_prod : Submodule kbC (Fin h → kbP kbC i B Lpole Dcap w t u) :=
      Submodule.pi Set.univ fun t_idx => K_at t_idx
    let crtEquiv := LinearEquiv.ofBijective crtMap hcrt_bij
    let sliceEquiv := LinearEquiv.ofBijective (toSlice kbC) (htoSlice_bij kbC)
    let K_pre : Submodule kbC (Fin BasisIdx.card → kbC) :=
      K_prod.comap (crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap)
    have hK_le : K_pre ≤ LinearMap.ker (M.map genericPoint).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, hker_iff kbC genericPoint (kdz BL.kgl) v]
      intro r hr
      set P_F := (toSlice kbC v).1
      have hdvd_t (t_idx : Fin h) :
          (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap kbC (kbN kbC) (α t_idx))) ^ Lpole :
              Polynomial (kbN kbC)) : ftH (kbN kbC)) ∣
            fuv (kdv D i) (liftAt genericPoint BL.num BL.den) (kgd i r P_F) := by
        have hker_mod := hv t_idx (Set.mem_univ _) r hr
        have hker_full : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (kbN kbC)) :
              ftH (kbN kbC)) ∣
            fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (kf4 (α t_idx) (kgd i r P_F)) := by
          rw [kf5]
          have hsub := kcY Lpole (kf4 (α t_idx) P_F)
          have hsub_hasse : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed kbC)) :
                kbT kbC) ∣
              (kgd i r (kf4 (α t_idx) P_F) -
                kgd i r (keN Lpole (kf4 (α t_idx) P_F))) := by
            rw [← map_sub]
            obtain ⟨W0, hW0⟩ := hsub
            refine ⟨kgd i r W0, ?_⟩
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
            rw [kcu, hW0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
            split_ifs
            · rw [kcu]
            · rw [map_zero]
          have hsub_fwd := map_dvd (fuv Polynomial.X
            (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
              (((D.constant i).map kcC).eval (α t_idx))
              (((D.slope i).map kcC).eval (α t_idx))))).toRingHom hsub_hasse
          have hC_X : fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed kbC))) =
              MvPolynomial.C (Polynomial.X ^ Lpole) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
            rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom,
              Polynomial.map_pow, Polynomial.map_X]
          change fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed kbC))) ∣
            fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (kgd i r (kf4 (α t_idx) P_F) -
                kgd i r (keN Lpole (kf4 (α t_idx) P_F))) at hsub_fwd
          rw [hC_X, map_sub] at hsub_fwd
          have hcrt_val : ((crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap) v t_idx).1 =
              keN Lpole (kf4 (α t_idx) P_F) := rfl
          rw [hcrt_val] at hker_mod
          have hadd := dvd_add hsub_fwd hker_mod
          simpa [sub_add_cancel] using hadd
        exact kdl (α t_idx) Lpole (kdv D i)
          (liftAt genericPoint BL.num BL.den)
          (residue i (-((D.offset i).map kcC).eval (α t_idx))
            (((D.constant i).map kcC).eval (α t_idx))
            (((D.slope i).map kcC).eval (α t_idx)))
          (hα_root t_idx)
          (kdy hlo D Crt i (α t_idx) (hα_root t_idx)
            (kcD hlo D i (hα_root t_idx)))
          (kgd i r P_F) hker_full
      have hprod_map : ((kdv D i).map (algebraMap kbC (kbN kbC))) ^ Lpole =
          ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (algebraMap kbC (kbN kbC) (α t_idx))) ^ Lpole := by
        rw [hα_prod, Polynomial.map_prod, ← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro t_idx _
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change (MvPolynomial.C (((kdv D i).map (algebraMap kbC (kbN kbC))) ^ Lpole)) ∣ _
      rw [hprod_map, map_prod]
      apply Finset.prod_dvd_of_coprime
      · intro t1 _ t2 _ hne
        have hne' : algebraMap kbC (kbN kbC) (α t1) ≠
            algebraMap kbC (kbN kbC) (α t2) :=
          fun h => hne (hα_inj ((algebraMap kbC (kbN kbC)).injective h))
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne'))).pow.map MvPolynomial.C
      · intro t_idx _; exact hdvd_t t_idx
    haveI : Module.Finite kbC (kbP kbC i B Lpole Dcap w t u) :=
      (fuo kbC i B Lpole Dcap w t u).1
    haveI : Module.Finite kbC (Fin h → kbP kbC i B Lpole Dcap w t u) :=
      Module.Finite.pi
    have hK_dim : Module.finrank kbC K_pre = Module.finrank kbC K_prod := by
      let eAll := sliceEquiv.trans crtEquiv
      let eqvPre : K_pre ≃ₗ[kbC] K_prod :=
        { toFun := fun x => ⟨eAll x.1, x.2⟩
          invFun := fun y => ⟨eAll.symm y.1, by
            change eAll (eAll.symm y.1) ∈ K_prod
            simpa using y.2⟩
          left_inv := fun x => Subtype.ext (eAll.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eAll.apply_symm_apply y.1)
          map_add' := fun x y => Subtype.ext (map_add eAll x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul eAll c x.1) }
      exact eqvPre.finrank_eq
    have hKprod_dim : Module.finrank kbC K_prod =
        ∑ t_idx : Fin h, Module.finrank kbC (K_at t_idx) := by
      let eqv : K_prod ≃ₗ[kbC] (∀ t_idx : Fin h, K_at t_idx) :=
        { toFun := fun x t_idx => ⟨x.1 t_idx, x.2 t_idx (Set.mem_univ _)⟩
          invFun := fun f => ⟨fun t_idx => (f t_idx).1, fun t_idx _ => (f t_idx).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : ∀ t_idx : Fin h, Module.Finite kbC (K_at t_idx) := fun t_idx =>
        Module.Finite.of_injective (K_at t_idx).subtype Subtype.val_injective
      rw [eqv.finrank_eq, Module.finrank_pi_fintype]
    have hsum_ge : h * K_low ≤
        ∑ t_idx : Fin h, Module.finrank kbC (K_at t_idx) := by
      calc h * K_low
          = ∑ _t_idx : Fin h, K_low := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ t_idx : Fin h, Module.finrank kbC (K_at t_idx) :=
            Finset.sum_le_sum fun t_idx _ =>
              hK _ _ _ (kcD hlo D i (hα_root t_idx))
    have hle_ker : Module.finrank kbC K_pre ≤
        Module.finrank kbC (LinearMap.ker (M.map genericPoint).mulVecLin) :=
      Submodule.finrank_mono hK_le
    omega
  have hrank_le : (M.map kgn).rank ≤ (M.map genericPoint).rank :=
    kbE.kgp M
  have hspec_rn := kdk (M.map kgn)
  have hgen_rn := kdk (M.map genericPoint)
  have hslice_dim := (fuo L i B (h * Lpole) Dcap w t u).2
  have hle_sub : K_low ≤ (B + 1) * Lpole * fup Dcap w t u := by
    have h1 : h * K_low ≤ h * ((B + 1) * Lpole * fup Dcap w t u) := by
      have : BasisIdx.card = h * ((B + 1) * Lpole * fup Dcap w t u) := by rw [hBasis_card]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 hlo
  have hmul_sub : h * ((B + 1) * Lpole * fup Dcap w t u - K_low) =
      BasisIdx.card - h * K_low := by
    rw [Nat.mul_sub, hBasis_card]; congr 1; ring
  omega
set_option maxSynthPendingDepth 16 in
theorem mvr
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:dZ0 h)(Crt:dZR D)
  (i:Fin 2)(B Lpole Dcap w t u g:ℕ):
  Module.finrank L (kbP L i B (h*Lpole) Dcap w t u) ≤
   h*((B+1)*Lpole*fup Dcap w t u -
    ((B+1)*fuh Dcap w t u Lpole g-fug Dcap w t u Lpole g)) +
   Module.finrank L
    (kbP L i B (h*Lpole) Dcap w t u ⊓
     mvq Crt i Lpole g:Submodule L dZ1):=
 mvs hlo hhi D Crt i B Lpole Dcap w t u g
  ((B+1)*fuh Dcap w t u Lpole g-fug Dcap w t u Lpole g)
  (fun a b c' hb=>fuk kbC i B Lpole Dcap w t u g a b c' hb)
set_option maxSynthPendingDepth 16 in
theorem fum
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:dZ0 h)(Crt:dZR D)
  (i:Fin 2)(Lpole Dcap w t u g A₀ A₁:ℕ)
  {U:Submodule L dZ1} [Module.Finite L U]
  (hU:U≤ftK Dcap w t u A₀ A₁):
  let A_act:=if i=0 then A₀ else A₁
  let A_oth:=if i=0 then A₁ else A₀
  Module.finrank L U ≤
   (A_oth+1)*h*((A_act+1)*Lpole*fup Dcap w t u -
    ((A_act+1)*fuh Dcap w t u Lpole g-fug Dcap w t u Lpole g)) +
   Module.finrank L (U⊓ful Crt i Lpole g:Submodule L dZ1):=by
 classical
 dsimp only
 set A_act:=if i=0 then A₀ else A₁
 set A_oth:=if i=0 then A₁ else A₀
 have hrect_bounds (s:Exponent) (hs:ftI A₀ A₁ s):s i≤A_act∧s (ke9 i)≤A_oth:=by
  fin_cases i
  · simpa[A_act,A_oth,ke9,ftI] using hs
  · simp only[A_act,A_oth,ke9,ftI] at hs ⊢;exact⟨hs.2,hs.1⟩
 let H_pow:Polynomial ftJ:=((D.block i).map MvPolynomial.C)^Lpole
 have hH_pow_monic:H_pow.Monic:=((D.monic i).map MvPolynomial.C).pow Lpole
 have hH_pow_deg:H_pow.natDegree=h*Lpole:=by
  rw[Polynomial.natDegree_pow,((D.monic i).natDegree_map MvPolynomial.C).trans (D.degree i),mul_comm]
 let Slice:=kbP L i A_act (h*Lpole) Dcap w t u
 let KerSlice:Submodule L Slice:=
  (Slice⊓mvq Crt i Lpole g:Submodule L dZ1).comap Slice.subtype
 let sliceMap (m:Fin (A_oth+1)):U →ₗ[L] Slice:=
  { toFun:=fun P=>⟨keK H_pow (kfa i m.1 P.1),fun e a s hnz=>by
     rw[kgb,kcs H_pow hH_pow_monic] at hnz
     have ha:a<h*Lpole:=by
      by_contra hge;push Not at hge
      apply hnz
      have hlt:=Polynomial.degree_modByMonic_lt ((kfa i m.1 P.1).coeff e) hH_pow_monic
      have h0:((kfa i m.1 P.1).coeff e %ₘ H_pow).coeff a=0:=by
       by_cases hm0:(kfa i m.1 P.1).coeff e %ₘ H_pow=0
       · simp[hm0]
       · apply Polynomial.coeff_eq_zero_of_natDegree_lt
         rw[Polynomial.degree_eq_natDegree hm0,Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,
          hH_pow_deg] at hlt
         have hlt':((kfa i m.1 P.1).coeff e %ₘ H_pow).natDegree<h*Lpole:=by
          exact_mod_cast hlt
         omega
      rw[h0,MvPolynomial.coeff_zero];rfl
     have hP_e:ftm Dcap w t u e:=by
      by_contra hnot
      apply hnz
      have he0:(kfa i m.1 P.1).coeff e=0:=by
       apply Polynomial.ext;intro b;apply MvPolynomial.ext;intro u0
       change ftM (kfa i m.1 P.1) e b u0=0
       rw[kcn]
       split_ifs
       · exact hU P.2 e b _ (fun hc=>hnot hc.1)
       · rfl
      rw[he0,Polynomial.zero_modByMonic,Polynomial.coeff_zero,MvPolynomial.coeff_zero];rfl
     have hs_ok:s i≤A_act∧s (ke9 i)=0:=by
      by_contra hnot
      apply hnz
      have hzero_coeff (q:Polynomial ftJ) (hq:∀b,(q.coeff b).coeff s=0):
        ((q %ₘ H_pow).coeff a).coeff s=0:=by
       let evS:Polynomial ftJ →ₗ[L] Polynomial L:=
        { toFun:=fun r=> ∑b∈r.support,Polynomial.monomial b ((r.coeff b).coeff s)
          map_add':=fun r1 r2=>by
           apply Polynomial.ext;intro b
           have hterm (r:Polynomial ftJ):
             (∑x∈r.support,Polynomial.monomial x ((r.coeff x).coeff s)).coeff b=(r.coeff b).coeff s:=by
            rw[Polynomial.finsetSum_coeff]
            simp_rw [Polynomial.coeff_monomial,Finsupp.single_apply]
            rw[Finset.sum_ite_eq']
            split_ifs with hb
            · rfl
            · rw[Polynomial.notMem_support_iff.mp hb,show(0:ftJ).coeff s=0 from by simp]
           rw[Polynomial.coeff_add,hterm (r1+r2),hterm r1,hterm r2,
            Polynomial.coeff_add,MvPolynomial.coeff_add]
          map_smul':=fun c r=>by
           apply Polynomial.ext;intro b
           have hterm (q0:Polynomial ftJ):
             (∑x∈q0.support,Polynomial.monomial x ((q0.coeff x).coeff s)).coeff b=(q0.coeff b).coeff s:=by
            rw[Polynomial.finsetSum_coeff]
            simp_rw [Polynomial.coeff_monomial,Finsupp.single_apply]
            rw[Finset.sum_ite_eq']
            split_ifs with hb
            · rfl
            · rw[Polynomial.notMem_support_iff.mp hb,show(0:ftJ).coeff s=0 from by simp]
           rw[RingHom.id_apply,Polynomial.coeff_smul,hterm (c•r),hterm r,
            Polynomial.coeff_smul,MvPolynomial.coeff_smul] }
       have hevS_coeff (r:Polynomial ftJ) (b:ℕ):(evS r).coeff b=(r.coeff b).coeff s:=by
        simp only[evS,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.finsetSum_coeff,
         Polynomial.coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw[Polynomial.notMem_support_iff.mp hb,MvPolynomial.coeff_zero];rfl
       have hevS_mul (pL:Polynomial L) (r:Polynomial ftJ):
         evS (pL.map MvPolynomial.C*r)=pL*evS r:=by
        apply Polynomial.ext;intro b
        rw[hevS_coeff,Polynomial.coeff_mul,Polynomial.coeff_mul,MvPolynomial.coeff_sum]
        apply Finset.sum_congr rfl;rintro ⟨b1,b2⟩ _
        rw[Polynomial.coeff_map,MvPolynomial.coeff_C_mul,hevS_coeff]
       have hdiv:=Polynomial.modByMonic_add_div q H_pow
       have hev_div:=congrArg evS hdiv
       have hH_eq:H_pow=(D.block i^Lpole).map MvPolynomial.C:=by
        simp[H_pow,Polynomial.map_pow]
       have hmul_div:evS (H_pow*(q /ₘ H_pow))=D.block i^Lpole*evS (q /ₘ H_pow):=by
        rw[hH_eq,hevS_mul]
       rw[map_add,hmul_div] at hev_div
       have hq0:evS q=0:=by apply Polynomial.ext;intro b;rw[hevS_coeff,hq b,Polynomial.coeff_zero]
       rw[hq0] at hev_div
       have hdvd:D.block i^Lpole∣evS (q %ₘ H_pow):=
        ⟨-(evS (q /ₘ H_pow)),by linear_combination hev_div⟩
       have hdeg_lt:(evS (q %ₘ H_pow)).degree<(D.block i^Lpole).degree:=by
        by_cases hz:evS (q %ₘ H_pow)=0
        · rw[hz,Polynomial.degree_zero,
           Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero)]
          exact WithBot.bot_lt_coe _
        · rw[Polynomial.degree_eq_natDegree hz,
           Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero),
           Polynomial.natDegree_pow,D.degree i]
          have hlt':(evS (q %ₘ H_pow)).natDegree<h*Lpole:=by
           by_contra hge;push Not at hge
           have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hz
           rw[Polynomial.leadingCoeff,hevS_coeff] at hlc
           have hltm:=Polynomial.degree_modByMonic_lt q hH_pow_monic
           by_cases hm0:q %ₘ H_pow=0
           · simp[hm0] at hlc
           · rw[Polynomial.degree_eq_natDegree hm0,
              Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,hH_pow_deg] at hltm
             have hlt_nat:(q %ₘ H_pow).natDegree<h*Lpole:=by exact_mod_cast hltm
             rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),MvPolynomial.coeff_zero] at hlc
             exact hlc rfl
          have hcomm:h*Lpole=Lpole*h:=mul_comm _ _
          exact_mod_cast (by omega:(evS (q %ₘ H_pow)).natDegree<Lpole*h)
       have hrem0:evS (q %ₘ H_pow)=0:=Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
       simpa[hevS_coeff] using congrArg (fun r:Polynomial L=>r.coeff a) hrem0
      apply hzero_coeff
      intro b
      change ftM (kfa i m.1 P.1) e b s=0
      rw[kcn]
      split_ifs with hs0
      · apply hU P.2 e b (s+Finsupp.single (ke9 i) m.1)
        intro hc
        have hbd:=hrect_bounds _ hc.2
        have hsi:(s+Finsupp.single (ke9 i) m.1) i=s i:=by
         have hne:i≠ke9 i:=by fin_cases i<;>decide
         simp[Finsupp.single_eq_of_ne hne]
        rw[hsi] at hbd
        exact hnot ⟨hbd.1,hs0⟩
      · rfl
     exact⟨hP_e,ha,hs_ok.1,hs_ok.2⟩⟩
    map_add':=fun P Q=>by
     apply Subtype.ext
     change keK H_pow (kfa i m.1 (P.1+Q.1)) =
      keK H_pow (kfa i m.1 P.1)+keK H_pow (kfa i m.1 Q.1)
     rw[map_add,keL _ hH_pow_monic]
    map_smul':=fun c P=>by
     apply Subtype.ext
     change keK H_pow (kfa i m.1 (c•P.1)) =
      c•keK H_pow (kfa i m.1 P.1)
     rw[map_smul,keM _ hH_pow_monic] }
 let Φ:U →ₗ[L] (Fin (A_oth+1)→ Slice ⧸ KerSlice):=
  LinearMap.pi fun m=>KerSlice.mkQ.comp (sliceMap m)
 have hker_le:Module.finrank L (LinearMap.ker Φ) ≤
   Module.finrank L (U⊓ful Crt i Lpole g:Submodule L dZ1):=by
  haveI:Module.Finite L (U⊓ful Crt i Lpole g:Submodule L dZ1):=
   Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  let incl:LinearMap.ker Φ →ₗ[L]
    (U⊓ful Crt i Lpole g:Submodule L dZ1):=
   { toFun:=fun x=>⟨x.1.1,x.1.2,fun m=>by
      by_cases hm:m≤A_oth
      · have hq0:=congrFun (LinearMap.mem_ker.mp x.2) ⟨m,by omega⟩
        have hmem:sliceMap ⟨m,by omega⟩ x.1∈KerSlice:=(Submodule.Quotient.mk_eq_zero _).mp hq0
        have hmod_pole:keK H_pow (kfa i m x.1.1)∈mvq Crt i Lpole g:=
         hmem.2
        intro r hr
        have hdiff_dvd:(MvPolynomial.C H_pow:dZ1) ∣
          (kfa i m x.1.1-keK H_pow (kfa i m x.1.1)):=by
         refine⟨∑e∈(kfa i m x.1.1).support,
          MvPolynomial.monomial e (((kfa i m x.1.1).coeff e) /ₘ H_pow), ?_⟩
         apply MvPolynomial.ext;intro e
         rw[MvPolynomial.coeff_sub,kcs H_pow hH_pow_monic,
          MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
         simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq',MvPolynomial.mem_support_iff]
         split_ifs with he
         · have hdiv:=Polynomial.modByMonic_add_div ((kfa i m x.1.1).coeff e) H_pow
           linear_combination -hdiv
         · have hz:(kfa i m x.1.1).coeff e=0:=by simpa using he
           rw[hz,Polynomial.zero_modByMonic,sub_zero,mul_zero]
        have hdiff_hasse:(MvPolynomial.C H_pow:dZ1) ∣
          (kgc i r (kfa i m x.1.1) -
           kgc i r (keK H_pow (kfa i m x.1.1))):=by
         rw[←map_sub]
         obtain⟨Q0,hQ0⟩:=hdiff_dvd
         refine⟨kgc i r Q0, ?_⟩
         apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
         rw[kgg,kgg,kcu,hQ0,
          MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C_mul,
          show H_pow=(D.block i^Lpole).map MvPolynomial.C from by simp[H_pow,Polynomial.map_pow],
          Polynomial.coeff_mul,Polynomial.coeff_mul,map_sum]
         apply Finset.sum_congr rfl;rintro ⟨a1,a2⟩ _
         rw[Polynomial.coeff_map, ←MvPolynomial.smul_eq_C_mul, ←MvPolynomial.smul_eq_C_mul,
          map_smul,kcu]
        have hdiff_fwd:=map_dvd (fuv (D.block i) (fuC i Crt)).toRingHom hdiff_hasse
        have hC_H:fuv (D.block i) (fuC i Crt) (MvPolynomial.C H_pow) =
          MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):=by
         change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C H_pow)=_
         rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom]
         congr 1;simp only[H_pow,Polynomial.map_pow,Polynomial.map_map]
         congr 1
        change fuv (D.block i) (fuC i Crt) (MvPolynomial.C H_pow)∣ _ at hdiff_fwd
        rw[hC_H,map_sub] at hdiff_fwd
        simpa[sub_add_cancel] using dvd_add hdiff_fwd (hmod_pole r hr)
      ·
       have hzero:kfa i m x.1.1=0:=by
        apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
        change ftM (kfa i m x.1.1) e a s=0
        rw[kcn]
        split_ifs with hs0
        · apply hU x.1.2 e a (s+Finsupp.single (ke9 i) m)
          intro hc
          have hbd:=(hrect_bounds _ hc.2).2
          simp[hs0] at hbd;omega
        · rfl
       rw[hzero];exact Submodule.zero_mem _⟩
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
  have hinj:Function.Injective incl:=fun x y hxy=>
   Subtype.ext (Subtype.ext (congrArg (fun z:(U⊓ful Crt i Lpole g:Submodule L dZ1)=>(z:dZ1)) hxy))
  exact LinearMap.finrank_le_finrank_of_injective hinj
 haveI:Module.Finite L Slice:=(fuo L i A_act (h*Lpole) Dcap w t u).1
 have hquot_le:Module.finrank L (Slice ⧸ KerSlice) ≤
   h*((A_act+1)*Lpole*fup Dcap w t u -
    ((A_act+1)*fuh Dcap w t u Lpole g-fug Dcap w t u Lpole g)):=by
  have hadd:=Submodule.finrank_quotient_add_finrank KerSlice
  have hker_eq:Module.finrank L KerSlice =
    Module.finrank L (Slice⊓mvq Crt i Lpole g:Submodule L dZ1):=by
   let eqv:KerSlice ≃ₗ[L] (Slice⊓mvq Crt i Lpole g:Submodule L dZ1):=
    { toFun:=fun x=>⟨x.1.1,x.1.2,x.2.2⟩
      invFun:=fun x=>⟨⟨x.1,x.2.1⟩,x.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
   exact eqv.finrank_eq
  have hcodim:Module.finrank L Slice ≤
    h*((A_act+1)*Lpole*fup Dcap w t u -
     ((A_act+1)*fuh Dcap w t u Lpole g-fug Dcap w t u Lpole g)) +
    Module.finrank L (Slice⊓mvq Crt i Lpole g:Submodule L dZ1):=
   mvr hlo hhi D Crt i A_act Lpole Dcap w t u g
  rw[hker_eq] at hadd
  omega
 haveI:Module.Finite L (Slice ⧸ KerSlice):=Module.Finite.of_surjective KerSlice.mkQ (Submodule.mkQ_surjective _)
 have htarget:Module.finrank L (Fin (A_oth+1)→ Slice ⧸ KerSlice) ≤
   (A_oth+1)*h*((A_act+1)*Lpole*fup Dcap w t u -
    ((A_act+1)*fuh Dcap w t u Lpole g-fug Dcap w t u Lpole g)):=by
  rw[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
   mul_assoc]
  exact Nat.mul_le_mul_left (A_oth+1) hquot_le
 have hnull:=Φ.finrank_range_add_finrank_ker
 have hrange:=(LinearMap.range Φ).finrank_le.trans htarget
 omega
def fuD(D w t u A₀ A₁ k W:ℕ)(e:Fin 3 →₀ ℕ)(a:ℕ)(s:Exponent):Prop:=
 ftm D w t u e∧ftI A₀ A₁ s∧a+ftU e*k<W+ft0 e
instance mvm (D w t u A₀ A₁ k W:ℕ) (e:Fin 3 →₀ ℕ) (a:ℕ) (s:Exponent):
  Decidable (fuD D w t u A₀ A₁ k W e a s):=by
 unfold fuD;infer_instance
def fub(D w t u A₀ A₁ k W:ℕ):Submodule L dZ1 where
 carrier:={P | ∀e a s, ¬ fuD D w t u A₀ A₁ k W e a s→ftM P e a s=0}
 zero_mem':=fun _ _ _ _=>dZX.dZY.mjk ..
 add_mem':=fun {P Q} hP hQ e a s hne=>by
  rw[dZX.dZY.ftN,hP e a s hne,hQ e a s hne,add_zero]
 smul_mem':=fun c {P} hP e a s hne=>by
  rw[dZX.dZY.ftO,hP e a s hne,mul_zero]
lemma fut(D w t u A₀ A₁ k W:ℕ):
  fub D w t u A₀ A₁ k W≤ftK D w t u A₀ A₁:=
 fun _ hP e a s hnot=>hP e a s fun hel=>hnot ⟨hel.1,hel.2.1⟩
set_option maxSynthPendingDepth 16 in
lemma fus(D w t u A₀ A₁ k W:ℕ):
  Module.Finite L (fub D w t u A₀ A₁ k W) ∧
   ((A₀+1)*(A₁+1):ℤ) *
    ((W:ℤ)*fup D w t u-(k:ℤ)*fuq D w t u+fur D w t u) ≤
   (Module.finrank L (fub D w t u A₀ A₁ k W):ℤ):=by
 classical
 let RectSet:Finset Exponent:=
  ((Finset.range (A₀+1)) ×ˢ (Finset.range (A₁+1))).map
   ⟨fun p=>Finsupp.equivFunOnFinite.symm ![p.1,p.2],by
    intro p₁ p₂ h
    have h0:=congrArg (fun f:Exponent=>f 0) h
    have h1:=congrArg (fun f:Exponent=>f 1) h
    ext<;>simpa using (by first | exact h0 | exact h1)⟩
 have hRect_mem (s:Exponent):s∈RectSet↔ftI A₀ A₁ s:=by
  simp only[RectSet,Finset.mem_map,Finset.mem_product,Finset.mem_range,
   Function.Embedding.coeFn_mk,ftI]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩;simp;omega
  · rintro ⟨h0,h1⟩;refine⟨(s 0,s 1),⟨by omega,by omega⟩, ?_⟩
    ext j;fin_cases j<;>simp
 let IdxSet:Finset ((Fin 3 →₀ ℕ)×ℕ×Exponent):=
  (khd D w t u).biUnion fun e=>
   (Finset.range (W+ft0 e-ftU e*k)).biUnion fun a=>
    RectSet.image fun s=>(e,a,s)
 have hIdx_mem (e:Fin 3 →₀ ℕ) (a:ℕ) (s:Exponent):
   (e,a,s)∈IdxSet↔fuD D w t u A₀ A₁ k W e a s:=by
  simp only[IdxSet,Finset.mem_biUnion,Finset.mem_image,kes,Finset.mem_range,
   hRect_mem,fuD]
  constructor
  · rintro ⟨e',he',a',ha',s',hs',h⟩
    rcases Prod.mk.inj h with ⟨rfl,h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl,rfl⟩
    exact⟨he',hs',by omega⟩
  · rintro ⟨he,hs,hlt⟩
    exact⟨e,he,a,by omega,s,hs,rfl⟩
 let bFun:IdxSet→fub D w t u A₀ A₁ k W:=fun x=>
  ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial x.1.2.2 (1:L))),
   fun e a s hnot=>by
    simp only[ftM,MvPolynomial.coeff_monomial]
    split_ifs with h1
    · subst h1;rw[Polynomial.coeff_monomial,Finsupp.single_apply]
      split_ifs with h2
      · subst h2;rw[MvPolynomial.coeff_monomial]
        split_ifs with h3
        · subst h3;exfalso;exact hnot ((hIdx_mem _ _ _).mp x.2)
        · rfl
      · simp
    · simp⟩
 have hli:LinearIndependent L bFun:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc x
  have hval:=congrArg (fun P:fub D w t u A₀ A₁ k W=>
   ftM P.1 x.1.1 x.1.2.1 x.1.2.2) hc
  simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,ftM,
   MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,
   Polynomial.coeff_smul,MvPolynomial.coeff_zero,Polynomial.coeff_zero,smul_eq_mul] at hval
  rw[Finset.sum_eq_single x] at hval
  · simpa[bFun] using hval
  · intro y _ hyx
    by_cases h1:y.1.1=x.1.1
    · by_cases h2:y.1.2.1=x.1.2.1
      · have h3:y.1.2.2≠x.1.2.2:=fun h=>hyx (Subtype.ext (Prod.ext h1 (Prod.ext h2 h)))
        simp[bFun,h1,h2,h3]
      · simp[bFun,h1,h2]
    · simp[bFun,h1]
  · intro h';exact(h' (Finset.mem_univ _)).elim
 have hsp:Submodule.span L (Set.range bFun)= ⊤ := by
  rw[eq_top_iff];intro P _
  have hPsum:P= ∑e∈P.1.support, ∑a∈(P.1.coeff e).support,
    ∑s∈((P.1.coeff e).coeff a).support,
     if hmem:(e,a,s)∈IdxSet then ftM P.1 e a s•bFun ⟨(e,a,s),hmem⟩ else 0:=by
   apply Subtype.ext;apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
   change ftM P.1 e a s =
    ((((∑e'∈P.1.support, ∑a'∈(P.1.coeff e').support,
     ∑s'∈((P.1.coeff e').coeff a').support,
      if hmem:(e',a',s')∈IdxSet then ftM P.1 e' a' s'•bFun ⟨(e',a',s'),hmem⟩ else 0:
      fub D w t u A₀ A₁ k W).1).coeff e).coeff a).coeff s
   simp only[Submodule.coe_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases hnz:ftM P.1 e a s=0
   · rw[hnz,eq_comm]
     refine Finset.sum_eq_zero fun e' _=>Finset.sum_eq_zero fun a' _=>Finset.sum_eq_zero fun s' _=> ?_
     split_ifs with hmem
     · by_cases he:e'=e
       · subst he;by_cases ha:a'=a
         · subst ha;by_cases hs:s'=s
           · subst hs;simp[hnz]
           · simp[bFun,hs]
         · simp[bFun,ha]
       · simp[bFun,he]
     · simp
   · have hs:s∈((P.1.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
     have ha:a∈(P.1.coeff e).support:=Polynomial.mem_support_iff.mpr fun h=>hnz (by simp[ftM,h])
     have he:e∈P.1.support:=MvPolynomial.mem_support_iff.mpr fun h=>hnz (by simp[ftM,h])
     have hel:(e,a,s)∈IdxSet:=(hIdx_mem e a s).mpr (by by_contra hnot;exact hnz (P.2 e a s hnot))
     rw[Finset.sum_eq_single e]
     · rw[Finset.sum_eq_single a]
       · rw[Finset.sum_eq_single s]
         · simp[bFun,hel]
         · intro s' _ hs';split_ifs<;>simp[bFun,hs']
         · intro h';exact(h' hs).elim
       · intro a' _ ha';refine Finset.sum_eq_zero fun s' _=> ?_;split_ifs<;>simp[bFun,ha']
       · intro h';exact(h' ha).elim
     · intro e' _ he';refine Finset.sum_eq_zero fun a' _=>Finset.sum_eq_zero fun s' _=> ?_
       split_ifs<;>simp[bFun,he']
     · intro h';exact(h' he).elim
  rw[hPsum]
  refine Submodule.sum_mem _ fun _ _=>Submodule.sum_mem _ fun _ _=>Submodule.sum_mem _ fun _ _=> ?_
  split_ifs with hmem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_,hmem⟩,rfl⟩)
  · exact Submodule.zero_mem _
 let B_basis:=Module.Basis.mk hli (le_of_eq hsp.symm)
 have hfin:Module.Finite L (fub D w t u A₀ A₁ k W):=Module.Finite.of_basis B_basis
 have hdim:Module.finrank L (fub D w t u A₀ A₁ k W)=IdxSet.card:=by
  rw[Module.finrank_eq_card_basis B_basis,Fintype.card_coe]
 have hcard:IdxSet.card =
   (A₀+1)*(A₁+1) * ∑e∈khd D w t u,(W+ft0 e-ftU e*k):=by
  unfold IdxSet
  rw[Finset.card_biUnion]
  · have hinner (e:Fin 3 →₀ ℕ):
      ((Finset.range (W+ft0 e-ftU e*k)).biUnion fun a=>RectSet.image fun s=>(e,a,s)).card =
      (A₀+1)*(A₁+1)*(W+ft0 e-ftU e*k):=by
     rw[Finset.card_biUnion]
     · have hterm (a:ℕ):(RectSet.image fun s=>(e,a,s)).card=(A₀+1)*(A₁+1):=by
        rw[Finset.card_image_of_injective _ (fun s1 s2 h=>by simpa using h)]
        simp[RectSet]
       rw[Finset.sum_congr rfl (fun a _=>hterm a),Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
     · intro a1 _ a2 _ hne
       change Disjoint _ _;rw[Finset.disjoint_left]
       intro x h1 h2;simp only[Finset.mem_image] at h1 h2
       obtain⟨_,_,rfl⟩:=h1;obtain⟨_,_,heq⟩:=h2
       exact hne (congrArg (fun z:(Fin 3 →₀ ℕ)×ℕ×Exponent=>z.2.1) heq).symm
    rw[Finset.sum_congr rfl (fun e _=>hinner e), ←Finset.mul_sum]
  · intro e1 _ e2 _ hne
    change Disjoint _ _;rw[Finset.disjoint_left]
    intro x h1 h2;simp only[Finset.mem_biUnion,Finset.mem_image] at h1 h2
    obtain⟨_,_,_,_,rfl⟩:=h1;obtain⟨_,_,_,_,heq⟩:=h2
    exact hne (congrArg Prod.fst heq).symm
 refine⟨hfin, ?_⟩
 rw[hdim,hcard,Nat.cast_mul,Nat.cast_mul,Nat.cast_sum]
 push_cast
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 have hsum_ge:
   ∑e∈khd D w t u,((W:ℤ)+(ft0 e:ℤ)-(ftU e:ℤ)*(k:ℤ)) ≤
   ∑e∈khd D w t u,(((W+ft0 e-ftU e*k:ℕ):ℤ)):=
  Finset.sum_le_sum fun e _=>by omega
 refine le_trans ?_ hsum_ge
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
  ←Finset.sum_mul,ftU,ft0]
 have h1:=congrArg (Nat.cast (R:=ℤ)) (kce D w t u)
 have h2:=congrArg (Nat.cast (R:=ℤ)) (mvd D w t u)
 have h3:=congrArg (Nat.cast (R:=ℤ)) (mve D w t u)
 push_cast at h1 h2 h3 ⊢
 rw[nsmul_eq_mul,h1,h2,h3];ring_nf;exact le_rfl
lemma mvu{D w t u A₀ A₁ k W:ℕ}(i:Fin 2)(r:ℕ)
  {P:dZ1}(hP:P∈fub D w t u A₀ A₁ k W):
  kgc i r P∈fub D w t u A₀ A₁ k W:=by
 intro e a s hnot
 rw[kco,kfT]
 have hnot':¬ fuD D w t u A₀ A₁ k W e a (s+Finsupp.single i r):=by
  intro hel
  apply hnot
  refine⟨hel.1, ?_,hel.2.2⟩
  have hr:=hel.2.1
  unfold ftI at hr ⊢
  fin_cases i<;>simp at hr<;>omega
 rw[show((P.coeff e).coeff a).coeff (s+Finsupp.single i r)=ftM P e a (s+Finsupp.single i r) from rfl,
  hP e a _ hnot',mul_zero]
end
end dRo.dRq
