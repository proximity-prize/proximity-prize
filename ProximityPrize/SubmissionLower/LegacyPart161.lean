-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart160
import ProximityPrize.SubmissionLower.LegacyPart182
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_UpperBranch5
section Merged_UpperBranch5
set_option autoImplicit true
namespace mn8
section
open a6C (Shape slots lGd)
def kept(U v g r:ℕ):ℕ:=
 if r≤g then slots U (r*v) else 0
end
section
open Finset
open a6C (Shape lGd slots triangle)
open mdp (miV miX aRo miN)
theorem mpE(top step t j U v g:ℕ)(hj:j≤t)(hs:0<step):
  (∑W∈range top,if t≤W+j then
   kept U v g (1+(top-1-W)/step-j) else 0) +
  ((∑a∈range g,(slots U (a*v)-slots U ((a+1)*v))*(top+j-t-step*(j+a))) +
   slots U (g*v)*(top+j-t-step*(j+g))) =
  triangle U*(top+j-t):=by
 let A:=kept U v g
 let L W:=1+(top-1-W)/step-j
 have hmono:Antitone A:=by
  intro a b hab
  by_cases hb:b≤g
  · simpa only[A,kept,ite_eq_left hb,ite_eq_left (hab.trans hb)] using
     miV U (Nat.mul_le_mul_right v hab)
  · simp[A,kept,hb]
 have hmin (l:ℕ):A (min (g+1) l)=A l:=by
  by_cases hl:l≤g+1
  · rw[min_eq_right hl]
  · rw[min_eq_left (by omega)]
    simp[A,kept,show ¬ g+1≤g by omega,show ¬ l≤g by omega]
 have hsplit:
   (∑a∈range (g+1),(A a-A (a+1))*(top+j-t-step*(j+a))) =
    (∑a∈range g,(slots U (a*v)-slots U ((a+1)*v))*(top+j-t-step*(j+a))) +
    slots U (g*v)*(top+j-t-step*(j+g)):=by
  rw[sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro a ha
    simp[A,kept,(mem_range.mp ha).le,Nat.succ_le_of_lt (mem_range.mp ha)]
  · simp[A,kept,show ¬ g+1≤g by omega]
 rw[←hsplit]
 change (∑W∈range top,if t≤W+j then A (L W) else 0)+_=_
 have hzero:A 0=triangle U:=by simp[A,kept,slots]
 rw[←hzero]
 simp_rw [←aRo top j t _ _ hj]
 rw[sum_comm (s:=range (g+1)), ←sum_add_distrib]
 have hbase:=aRo top j t 0 (A 0) hj
 rw[Nat.sub_zero] at hbase
 rw[←hbase]
 apply sum_congr rfl
 intro W hW
 have hWt:=mem_range.mp hW
 by_cases h:t≤W+j
 · simp only[h,true_and,Nat.add_zero,hWt,ite_true]
   have hsum:=miX A hmono (g+1) (L W)
   rw[hmin,add_comm] at hsum
   rw[←hsum]
   congr 1
   apply sum_congr rfl
   intro a _
   simp only[show a<L W↔W+step*(j+a)<top from miN _ _ _ _ _ hWt hs]
 · simp[h]
end
end mn8
end Merged_UpperBranch5
end Merged_UpperBranch5
section Merged_KoalaRectPoleBalance
section Merged_UpperBranch1
set_option autoImplicit true
section
namespace mn1
open a6C (Shape lGd)
open scoped BigOperators
noncomputable def mpz(s:Shape):ℕ:=
 lGd s (fun q _=>s.B+s.J-q)
noncomputable def mnE(s:Shape):ℕ:=
 262144*lGd s (fun q j=>s.m+min q s.J-(q+2*j))
def moC(B J t q:ℕ):ℕ:=
 let low:=J-t
 let high:=min J (B+2*J-1-t)
 min q high+1-low
def mpo(B J t q:ℕ):ℕ:=
 min (moC B J t q) (B+2*J-(t+q))
def mo6(B J t R:ℕ):ℕ:=
 (Finset.range (B+1)).inf' Finset.nonempty_range_add_one fun k=>
  R*k + ∑q∈Finset.range (B+1),(q-k)*moC B J t q
def mpg(B J t:ℕ):ℕ:=
 let R:= ∑q∈Finset.range (B+1),mpo B J t q
 mo6 B J t R - ∑q∈Finset.range (B+1),q*mpo B J t q
def mo3(B J:ℕ):ℕ:=
 ∑t∈Finset.range (B+2*J),mpg B J t
end mn1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace mn1
noncomputable section
section
open K1 (I)
open a6C (L FX Shape)
open dZW Polynomial
open scoped Polynomial BigOperators
open l2M (l5q)
open l2M (l3a l3b l7J l5p)
theorem mqU{h}(hhi:h≤131070){D:dZ0 h}
  (Crt:dZR D)(s:Shape)(P:Source)(hp:P∈l6f Crt s)
  (hs:∀j i a e,l3E P j i a e≠0 →
   a+(i+j)*(131071+h)<(s.B+s.J)*(2*h)+j):P=0:=by
 by_contra hP
 let j:=P.natDegree
 let i:=P.leadingCoeff.natDegree
 let g:=P.leadingCoeff.leadingCoeff
 have hg:g≠0:=leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
 obtain⟨e,he⟩:∃e,g.leadingCoeff.coeff e≠0:=by
  by_contra! hh
  exact(leadingCoeff_ne_zero.mpr hg) (MvPolynomial.eq_zero_iff.mpr hh)
 have hcoeff:l3E P j i g.natDegree e≠0:=by
  simpa[l3E,j,i,g,coeff_natDegree] using he
 have hlt:=hs j i g.natDegree e hcoeff
 let H:=l6k D
 have hm:H.Monic:=((D.monic 0).mul (D.monic 1)).map _
 have hd:H.natDegree=2*h:=l2E.l6l D
 have hinj:Function.Injective (algebraMap ftJ SeedField):=
  IsFractionRing.injective ftJ SeedField
 have hg':l4Y g≠0:=Polynomial.map_ne_zero_iff hinj |>.2 hg
 have hdeg:(l4Y g).natDegree=g.natDegree:=Polynomial.natDegree_map_eq_of_injective hinj g
 obtain⟨Q,hQ⟩:=hp
 have hdvd:H^(s.B+s.J)∣l4Y g*H^(i+j):=by
  refine⟨(Q.coeff j).coeff i, ?_⟩
  have hc:=congrArg (fun R:l2Q=>(R.coeff j).coeff i) hQ
  change ((forward Crt P).coeff j).coeff i=_ at hc
  have hlead:=l5q Crt P
  dsimp only at hlead
  rw[show j=P.natDegree from rfl,show i=P.leadingCoeff.natDegree from rfl,hlead] at hc
  simpa only[l5f,RingHom.comp_apply,coeff_C_mul,H,i,j,g] using hc
 have hlo:=natDegree_le_of_dvd hdvd (mul_ne_zero hg' (pow_ne_zero _ hm.ne_zero))
 rw[natDegree_mul hg' (pow_ne_zero _ hm.ne_zero),hdeg,natDegree_pow,natDegree_pow,hd] at hlo
 have hweights:(i+j)*(131071+h)=(i+j)*(2*h)+(i+j)*(131071-h):=by
  rw[←Nat.mul_add]
  congr 1
  omega
 have hj:j≤(i+j)*(131071-h):=(Nat.le_add_left j i).trans
  (by simpa using Nat.mul_le_mul_left (i+j) (show 1≤131071-h by omega))
 rw[hweights] at hlt
 omega
private theorem ker_zero{h}(hhi:h≤131070){D:dZ0 h}(Crt:dZR D)
  (word:I→ L)(s:Shape):(l3a Crt word s 0).ker= ⊥ := by
 apply bot_unique
 intro P hP
 rw[Submodule.mem_bot]
 apply Subtype.ext
 apply mqU hhi Crt s P P.property.2
 intro j i a e hn
 simpa only[zero_add] using l7J ⟨P,hP⟩ hn
theorem telescope{h:ℕ}(hraw:h≤131070){D:dZ0 h}
  (Crt:dZR D)(word:I→ L)(s:Shape)(W:ℕ):
  Module.finrank L (complete Crt word s W) ≤
   ∑t∈Finset.range (W+1),Module.finrank FX (l4p Crt word s t):=by
 induction W with
 | zero=>
  have hr:=(l3a Crt word s 0).finrank_range_add_finrank_ker
  rw[ker_zero hraw Crt word s,finrank_bot,add_zero] at hr
  simpa[←hr] using l3b Crt word s 0
 | succ W ih=>
  rw[Finset.sum_range_succ]
  have hr:=(l3a Crt word s (W+1)).finrank_range_add_finrank_ker
  have ha:=l3b Crt word s (W+1)
  have hb:=l5p Crt word s W
  omega
end
section
open Polynomial
open a6C (L FX Shape a7X triangle)
open dZW kbE kbF
open P1 (K I)
open scoped BigOperators Polynomial
open kbE (l6g)
open mi1 (mje)
def c1:Prop:=
 ∀(F:Type) [Field F] [CharP F K1.p] (s:Shape),
  s.B<K1.p →
  ∀(H:(Polynomial F)) (lift:(Polynomial (kbN F)))
   (α:F)(side:Fin 2)(a b c:F),
   H.eval α=0→H.derivative.eval α≠0→ b≠0 →
   lift.eval (algebraMap F (kbN F) α)=residue side a b c →
   ∃d:Fin (mpz s)→ℕ,
    (∑r,d r)≤ mo3 s.B s.J ∧
    ∃lAZ:Fin (mpz s)→l2Y F →ₗ[F] Seed F,
     (∀r P,l2W s P→l2V s.U (d r) side (lAZ r P)) ∧
     ∀P,l2W s P→(∀r,lAZ r P=0) →
      (l5f ((Polynomial.X (R:=kbN F) -
        Polynomial.C (algebraMap F (kbN F) α))^(s.B+s.J)):
       l2z (kbN F))∣forward H lift P
private abbrev mog{h:ℕ}(s:Shape)(d:Fin (2*h)→Fin (mpz s)→ℕ):=
 Σ t:Fin (2*h),Σ r:Fin (mpz s),Fin (triangle s.U+(s.U+1)*d t r)
private theorem mqy{h:ℕ}(s:Shape)
  (d:Fin (2*h)→Fin (mpz s)→ℕ)(hd:∀t,(∑r,d t r)≤ mo3 s.B s.J):
  Fintype.card (mog s d)≤l6e h s+2*h*(s.U+1)*mo3 s.B s.J:=by
 classical
 simp only[mog,Fintype.card_sigma,Fintype.card_fin]
 calc
  (∑t:Fin (2*h), ∑r:Fin (mpz s),(triangle s.U+(s.U+1)*d t r)) ≤
    ∑_:Fin (2*h),(mpz s*triangle s.U+(s.U+1)*mo3 s.B s.J):=by
   apply Finset.sum_le_sum
   intro t _
   rw[Finset.sum_add_distrib, ←Finset.mul_sum]
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
  _=l6e h s+2*h*(s.U+1)*mo3 s.B s.J:=by
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   change (2*h)*(mpz s*triangle s.U+(s.U+1)*mo3 s.B s.J)=_
   unfold l6e mpz
   ring
private theorem mqD(hlocal:c1)
  {F ι:Type} [Field F][CharP F K1.p][Fintype ι]{h:ℕ}
  {H:(Polynomial F)}{lift:(Polynomial (kbN F))}
  (G:l2X h H lift)(s:Shape)(hs:s.B<K1.p)(P:ι→l2Y F)
  (hP:∀k,l2W s (P k)){n:ℕ}(M:Matrix (Fin n) ι F)
  (hM:∀v,M.mulVec v=0↔l2P s H lift (Fintype.linearCombination F P v)):
  M.rank≤l6e h s+2*h*(s.U+1)*mo3 s.B s.J:=by
 classical
 have ht (t:Fin (2*h)):=hlocal F s hs H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
  (G.afN t) (G.simple t) (G.dNz t) (G.l3z t)
 choose d hd lAZ hwindow htest using ht
 have hread (t:Fin (2*h)) (r:Fin (mpz s)):=l7b F s.U (d t r) (G.side t)
 choose read hread using hread
 let f:(ι→F) →ₗ[F] (mog s d→F):=
  LinearMap.pi fun r=>
   ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
    ((lAZ r.1 r.2.1).comp (Fintype.linearCombination F P))
 have hker:LinearMap.ker f≤LinearMap.ker M.mulVecLin:=by
  intro v hv
  apply LinearMap.mem_ker.mpr
  apply(hM v).mpr
  apply l6g s G
  intro t
  have hv':=l7l hP v
  apply htest t _ hv'
  intro r
  apply hread t r _ (hwindow t r _ hv')
  funext k
  exact congrFun (LinearMap.mem_ker.mp hv) ⟨t,r,k⟩
 have hn:=Submodule.finrank_mono hker
 have hr:Module.finrank F (LinearMap.range f) ≤
   l6e h s+2*h*(s.U+1)*mo3 s.B s.J:=by
  refine(LinearMap.range f).finrank_le.trans ?_
  rw[Module.finrank_pi]
  exact mqy s d hd
 have hf:=f.finrank_range_add_finrank_ker
 have hm:=M.mulVecLin.finrank_range_add_finrank_ker
 unfold Matrix.rank
 omega
theorem aCw(hlocal:c1){h:ℕ}(hpos:0<h)(hchar:h<K1.p)
  {D:dZ0 h}(Crt:dZR D)(word:I→ L)(s:Shape)(hs:s.B<K1.p)(W:ℕ):
  Module.finrank L (l3R h word s W) ≤
   l6e h s+2*h*(s.U+1)*mo3 s.B s.J +
    Module.finrank L (complete Crt word s W):=by
 classical
 obtain⟨E⟩:=mje hpos hchar D Crt
 let A:=l3R h word s W
 let _:Module.Finite L A:=l3S h word s W
 let d:=Module.finrank L A
 let basis:=Module.finBasis L A
 let P:Fin d→ Source:=fun k=>basis k
 have hP (k:Fin d):l2W s (P k):=l3T (basis k).property
 obtain⟨n,M,hspecial,hg⟩:=l2L.proof E s (Fin d) P hP
 let embed:=genericPoint.comp (Polynomial.C (R:=L))
 let _:CharP L K1.p:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 let _:CharP kbC K1.p:=
  charP_of_injective_ringHom (f:=embed) (fyV.comp Polynomial.C_injective) K1.p
 have hgen:=mqD hlocal E.l40 s hs _
  (fun k=>l7m embed (hP k)) _ hg
 have hrank:=(kgp M).trans hgen
 let f:=(M.map kgn).mulVecLin
 have hf:∀v:Fin d→ L,
   Fintype.linearCombination L P v=((basis.equivFun.symm v:A):Source):=by
  intro v
  rw[Fintype.linearCombination_apply,Module.Basis.equivFun_symm_apply]
  symm
  simpa only[map_smul,Submodule.subtype_apply,P] using
   map_sum A.subtype (fun k=>v k•basis k) Finset.univ
 have hk (v:LinearMap.ker f):
   ((basis.equivFun.symm (v:Fin d→ L):A):Source)∈complete Crt word s W:=by
  have hv:=(hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
  rw[hf] at hv
  exact⟨(basis.equivFun.symm v.val).property,hv⟩
 let g:LinearMap.ker f →ₗ[L] complete Crt word s W:=
  LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
   (LinearMap.ker f).subtype) hk
 let _:Module.Finite L (complete Crt word s W):=
  Module.Finite.of_injective (Submodule.inclusion inf_le_left)
   (Submodule.inclusion_injective _)
 have hginj:Function.Injective g:=by
  intro v w hvw
  apply Subtype.ext
  apply basis.equivFun.symm.injective
  apply Subtype.ext
  exact congrArg (fun x:complete Crt word s W=>(x:Source)) hvw
 have hkd:=LinearMap.finrank_le_finrank_of_injective hginj
 have hdf:=f.finrank_range_add_finrank_ker
 rw[Module.finrank_pi,Fintype.card_fin] at hdf
 change Module.finrank L (LinearMap.range f)≤_ at hrank
 change d≤_
 omega
end
end
end mn1
end
section
set_option autoImplicit false
namespace mn2
noncomputable section
section
open Polynomial
open a6C (Shape)
open kbE l2I
open mn1 (moC mpo)
open scoped BigOperators Polynomial
abbrev Offset(s:Shape):=Fin (s.B+2*s.J)
def moV(s:Shape)(t:Offset s):ℕ:=s.J-t.val
def mpj(s:Shape)(t:Offset s)(q:Grade s):ℕ:=
 s.B+2*s.J-(t.val+q.val)
abbrev dQB(s:Shape) (t:Offset s):=
 Σ q:Grade s,Fin (moC s.B s.J t.val q.val)
abbrev Pivot(s:Shape) (t:Offset s):=
 Σ q:Grade s,Fin (mpo s.B s.J t.val q.val)
def moE{s:Shape}{t:Offset s}(u:dQB s t):ℕ:=
 moV s t+u.2.val
def moF{s:Shape}{t:Offset s}(u:dQB s t):ℕ:=
 t.val+moE u-s.J
def mpk{R:Type} [Semiring R](l n h:ℕ):
  Matrix (Fin (min n h)) (Fin n) R:=
 fun i j=>((l+j.val).choose i.val:R)
def mob(F:Type)[Field F](l n h:ℕ):Prop:=
 ∀i<h, ∃w:Fin (min n h)→F, ∀j:Fin n,
  ((l+j.val).choose i:F)= ∑r,w r*mpk l n h r j
def moa(F:Type)[Field F](l n h:ℕ):Prop:=
 ∃e:Fin (min n h) ↪ Fin n,
  ((mpk (R:=F) l n h).submatrix id e).det≠0
def mpy{R:Type} [CommSemiring R](s:Shape)(t:Offset s)(z:R):
  Matrix (Pivot s t) (dQB s t) R:=
 fun r u=>
  let j:=moE u
  if r.1.val≤u.1.val∧j≤r.1.val then
   ((j.choose r.2.val:R)*((u.1.val-j).choose (r.1.val-j):R)) *
    z^(u.1.val-r.1.val)
  else 0
def input{F:Type} [Field F](α:F){s:Shape}{t:Offset s}(u:dQB s t):
  l2Y F →ₗ[F] Seed F:=
 l5d α (moE u) (u.1.val-moE u) (moF u)
def mpi{F:Type} [Field F](a b c:F):mn0 F:=
 let z:=algebraMap (Polynomial F) (mn0 F) Polynomial.X
 algebraMap F (mn0 F) a*z /
  (algebraMap F (mn0 F) b+algebraMap F (mn0 F) c*z)
def mnT{F ι κ:Type} [Field F][Fintype ι][DecidableEq ι]
  (M:Matrix ι κ (mn0 F))(D:ℕ):Prop:=
 (∃e:ι ↪ κ,(M.submatrix id e).det≠0) ∧
 ∃scale:mn0 F,scale≠0 ∧
  ∀e:ι ↪ κ, ∃g:(Polynomial F),g.natDegree≤D ∧
   algebraMap (Polynomial F) (mn0 F) g=scale*(M.submatrix id e).det
end
section
open a6C (Shape lGd)
open kbE (Grade l2y l2N)
open mn1 (moC mpo mpz mo3)
open scoped BigOperators
theorem mo5(s:Shape)(t:Offset s)(q:Grade s)(i:ℕ)
  (hi:i< moC s.B s.J t.val q.val):
  moV s t+i≤ min q.val s.J ∧
   t.val+(moV s t+i)-s.J<s.B+s.J:=by
 change i< min q.val (min s.J (s.B+2*s.J-1-t.val))+1 -
  (s.J-t.val) at hi
 have hq:min q.val (min s.J (s.B+2*s.J-1-t.val))≤q.val:=min_le_left ..
 have hj:=(min_le_right q.val _).trans (min_le_left s.J (s.B+2*s.J-1-t.val))
 have ht:=(min_le_right q.val _).trans (min_le_right s.J (s.B+2*s.J-1-t.val))
 have htl:t.val<s.B+2*s.J:=t.isLt
 unfold moV
 rw[le_min_iff]
 omega
private abbrev mnQ(s:Shape):=Σ t:Offset s,Pivot s t
private abbrev mnP(s:Shape):=Σ q:Grade s,l2N s q.val
private def toLocal(s:Shape)(r:mnQ s):mnP s:=
 let t:=r.1
 let q:=r.2.1
 let i:=r.2.2.val
 let j:=moV s t+i
 let x:=t.val+j-s.J
 have hi:i< min (moC s.B s.J t.val q.val) (mpj s t q):=r.2.2.isLt
 have hj:=(mo5 s t q i (hi.trans_le (min_le_left ..))).1
 have hrow:x<s.B+s.J-q.val:=by
  have h:=hi.trans_le (min_le_right _ _)
  have hjJ:=hj.trans (min_le_right _ _)
  have hq:=q.isLt
  dsimp[x,j,moV,mpj] at *
  omega
 ⟨q,⟨x,hrow⟩,⟨j,Nat.lt_succ_of_le hj⟩⟩
private theorem toLocal_injective(s:Shape):Function.Injective (toLocal s):=by
 rintro ⟨t,q,i⟩ ⟨t',q',i'⟩ h
 have hq:q=q':=congrArg Sigma.fst h
 have hx:=congrArg (fun y:mnP s=>y.2.1.val) h
 have hj:=congrArg (fun y:mnP s=>y.2.2.val) h
 change t.val+(moV s t+i.val)-s.J =
  t'.val+(moV s t'+i'.val)-s.J at hx
 change moV s t+i.val=moV s t'+i'.val at hj
 have ht:t=t':=by
  apply Fin.ext
  unfold moV at hx hj
  omega
 subst t'
 subst q'
 have hi:i=i':=Fin.ext (by omega)
 subst i'
 rfl
private theorem toLocal_surjective(s:Shape):Function.Surjective (toLocal s):=by
 rintro ⟨q,x,j⟩
 have hq:=q.isLt
 have hx:=x.isLt
 have hj:j.val≤ min q.val s.J:=Nat.lt_succ_iff.mp j.isLt
 have hjq:=hj.trans (min_le_left _ _)
 have hjJ:=hj.trans (min_le_right _ _)
 let t:Offset s:=⟨x.val+s.J-j.val,by omega⟩
 have ht:t.val+j.val=x.val+s.J:=by dsimp[t];omega
 have hfirst:moV s t≤j.val:=by unfold moV;omega
 let i:=j.val-moV s t
 have hji:moV s t+i=j.val:=by dsimp[i];omega
 have hhigh:j.val≤ s.B+2*s.J-1-t.val:=by omega
 have hcol:i< moC s.B s.J t.val q.val:=by
  unfold moC
  change i< min q.val (min s.J (s.B+2*s.J-1-t.val))+1-moV s t
  have hmin:=le_min hjq (le_min hjJ hhigh)
  omega
 have hrow:i< mpj s t q:=by
  unfold mpj
  unfold moV at hji
  omega
 let r:mnQ s:=⟨t,q,⟨i,lt_min hcol hrow⟩⟩
 refine⟨r,Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))⟩
 · change t.val+(moV s t+i)-s.J=x.val
   omega
 · exact hji
private theorem moh(s:Shape):
  Fintype.card (mnQ s)=mpz s:=by
 classical
 rw[Fintype.card_congr (Equiv.ofBijective _ ⟨toLocal_injective s,toLocal_surjective s⟩)]
 simp only[mnP,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
  mpz,lGd]
 rw[Fin.sum_univ_eq_sum_range (fun q=>(s.B+s.J-q)*(min q s.J+1)) (s.B+1)]
 apply Finset.sum_congr rfl
 intro q _
 simp[Nat.mul_comm]
def mqw(s:Shape):Fin (mpz s) ≃ mnQ s:=
 (Fintype.equivFinOfCardEq (moh s)).symm
theorem mqx(s:Shape)(d:∀t:Offset s,Pivot s t→ℕ)
  (hd:∀t,(∑r,d t r)≤ mn1.mpg s.B s.J t.val):
  (∑k,d (mqw s k).1 (mqw s k).2)≤ mo3 s.B s.J:=by
 calc
  _= ∑k:mnQ s,d k.1 k.2:=
   Fintype.sum_equiv (mqw s) _ _ (fun _=>rfl)
  _= ∑t:Offset s, ∑r,d t r:=Fintype.sum_sigma _
  _≤ ∑t:Offset s,mn1.mpg s.B s.J t.val:=
   Finset.sum_le_sum fun t _=>hd t
  _=_:=Fin.sum_univ_eq_sum_range _ _
end
section
open Matrix
open scoped BigOperators Matrix
private def bfq{R:Type} [Semiring R](l m:ℕ):Matrix (Fin m) (Fin m) R:=
 fun i j=>((l+j.val).choose i.val:R)
private theorem moL{R:Type} [CommRing R](l m:ℕ):
  (bfq (R:=R) l m).det=1:=by
 let L:Matrix (Fin m) (Fin m) R:=fun i k=>
  if k.val≤ i.val then (l.choose (i.val-k.val):R) else 0
 let U:Matrix (Fin m) (Fin m) R:=fun k j=>(j.val.choose k.val:R)
 have hLU:bfq l m=L*U:=by
  ext i j
  rw[Matrix.mul_apply]
  change ((l+j.val).choose i.val:R) =
   ∑k:Fin m,
    (if k.val≤ i.val then (l.choose (i.val-k.val):R) else 0) *
     (j.val.choose k.val:R)
  rw[Nat.add_comm l j.val,Nat.add_choose_eq,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum,
   Fin.sum_univ_eq_sum_range (fun k=>
    (if k≤ i.val then (l.choose (i.val-k):R) else 0)*(j.val.choose k:R)) m]
  calc
   _= ∑k∈Finset.range (i.val+1),
     (if k≤ i.val then (l.choose (i.val-k):R) else 0)*(j.val.choose k:R):=by
    apply Finset.sum_congr rfl
    intro k hk
    simp[Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),mul_comm]
   _=_:=by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
    intro k _ hk
    have hki:¬ k≤ i.val:=fun h=>hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp[hki]
 have hL:L.IsLowerTriangular:=by
  intro i k hik
  change (if k.val≤ i.val then (l.choose (i.val-k.val):R) else 0)=0
  exact ite_eq_right (not_le_of_gt (show i.val<k.val from hik))
 have hU:U.IsUpperTriangular:=by
  intro i j hij
  change (j.val.choose i.val:R)=0
  rw[Nat.choose_eq_zero_of_lt (show j.val< i.val from hij),Nat.cast_zero]
 rw[hLU,Matrix.det_mul,Matrix.det_of_isLowerTriangular L hL,Matrix.det_of_isUpperTriangular hU]
 simp[L,U]
theorem mpl(F:Type)[Field F](l n h:ℕ):moa F l n h:=by
 let e:Fin (min n h) ↪ Fin n:=Fin.castLEEmb (min_le_left n h)
 refine⟨e, ?_⟩
 change (bfq (R:=F) l (min n h)).det≠0
 rw[moL]
 exact one_ne_zero
theorem mpm(F:Type)[Field F](l n h:ℕ):mob F l n h:=by
 classical
 intro i hi
 unfold mpk
 by_cases hle:h≤n
 · rw[min_eq_right hle]
   let k:Fin h:=⟨i,hi⟩
   refine⟨fun r=>if r=k then 1 else 0,fun j=> ?_⟩
   rw[Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
   · simp[k]
   · intro r _ hne
     simp[hne]
 · rw[min_eq_left (le_of_not_ge hle)]
   let B:=bfq (R:=F) l n
   have hB:B.det=1:=moL l n
   let:Invertible B:=B.invertibleOfIsUnitDet (hB.symm ▸ isUnit_one)
   let v:Fin n→F:=fun j=>((l+j.val).choose i:F)
   refine⟨v ᵥ* ⅟B,fun j=> ?_⟩
   change v j=((v ᵥ* ⅟B) ᵥ* B) j
   rw[Matrix.vecMul_vecMul,invOf_mul_self,Matrix.vecMul_one]
end
end
end mn2
section
set_option backward.isDefEq.respectTransparency false
namespace mn2
noncomputable section
open Polynomial Matrix
open a6C (Shape)
section
open kbE (Grade)
open mn1 (moC mpo mo6 mpg)
open scoped BigOperators Matrix Polynomial
private def mo8{s:Shape}{t:Offset s}(e:Pivot s t ↪ dQB s t):ℕ:=
 (∑r,(e r).1.val) - ∑r:Pivot s t,r.1.val
private theorem mo9{s:Shape}{t:Offset s}(e:Pivot s t ↪ dQB s t):
  mo8 e≤ mpg s.B s.J t.val:=by
 classical
 have hpivot:(∑r:Pivot s t,r.1.val) =
   ∑q∈Finset.range (s.B+1),q*mpo s.B s.J t.val q:=by
  simp only[Pivot,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   nsmul_eq_mul,Nat.cast_id]
  rw[Fin.sum_univ_eq_sum_range (fun q=>mpo s.B s.J t.val q*q) (s.B+1)]
  simp only[Nat.mul_comm (mpo s.B s.J t.val _) _]
 unfold mo8 mpg
 rw[hpivot]
 apply Nat.sub_le_sub_right
 unfold mo6
 apply Finset.le_inf'
 intro k _
 have hexcess:
   (∑r,((e r).1.val-k))≤ ∑u:dQB s t,(u.1.val-k):=by
  calc
   _= ∑u∈Finset.univ.map e,(u.1.val-k):=
    (Finset.sum_map (Finset.univ:Finset (Pivot s t)) e (fun u=>u.1.val-k)).symm
   _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intros
    positivity)
 calc
  (∑r,(e r).1.val)≤ ∑r,(k+((e r).1.val-k)):=
   Finset.sum_le_sum fun r _=>by omega
  _≤Fintype.card (Pivot s t)*k + ∑u:dQB s t,(u.1.val-k):=by
   rw[Finset.sum_add_distrib]
   simp only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   exact Nat.add_le_add_left hexcess _
  _=_:=by
   simp only[Pivot,dQB,Fintype.sum_sigma,Fintype.card_sigma,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
   rw[Fin.sum_univ_eq_sum_range (fun q=>mpo s.B s.J t.val q) (s.B+1),
    Fin.sum_univ_eq_sum_range (fun q=>moC s.B s.J t.val q*(q-k)) (s.B+1)]
   simp only[Nat.mul_comm (moC s.B s.J t.val _) (_-_)]
private theorem mpb{R:Type} [CommRing R]{s:Shape}{t:Offset s}
  (e:Pivot s t ↪ dQB s t)(z:R):
  ((mpy s t z).submatrix id e).det =
   ((mpy s t (1:R)).submatrix id e).det*z^mo8 e:=by
 classical
 rw[Matrix.det_apply',Matrix.det_apply',Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro σ _
 simp only[Matrix.submatrix_apply,id_eq,mul_assoc]
 congr 1
 by_cases hgood:∀i,(σ i).1.val≤(e i).1.val
 · have he (i:Pivot s t):
     mpy s t z (σ i) (e i)=mpy s t (1:R) (σ i) (e i) *
      z^((e i).1.val-(σ i).1.val):=by
    by_cases hj:moE (e i)≤(σ i).1.val<;>simp[mpy,hgood i,hj]
   have hw:(∑i,((e i).1.val-(σ i).1.val))=mo8 e:=by
    rw[Finset.sum_tsub_distrib _ (fun i _=>hgood i),mo8,
     Equiv.sum_comp σ (fun r:Pivot s t=>r.1.val)]
   simp only[he,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hw]
 · push Not at hgood
   obtain⟨i,hi⟩:=hgood
   have hz (v:R):mpy s t v (σ i) (e i)=0:=by
    simp[mpy,not_le_of_gt hi]
   rw[Finset.prod_eq_zero (Finset.mem_univ i) (hz z),
    Finset.prod_eq_zero (Finset.mem_univ i) (hz 1),zero_mul]
private theorem mpe{R:Type} [Field R](s:Shape)(t:Offset s)(z:R):
  ∃e:Pivot s t ↪ dQB s t,((mpy s t z).submatrix id e).det≠0:=by
 classical
 have h (q:Grade s):=mpl R (moV s t) (moC s.B s.J t.val q.val)
  (mpj s t q)
 choose eq hEq using h
 let e:Pivot s t ↪ dQB s t:=⟨fun r=>⟨r.1,eq r.1 r.2⟩,by
  rintro ⟨q,i⟩ ⟨q',j⟩ hh
  have hq:q=q':=congrArg Sigma.fst hh
  subst q'
  have heq:eq q i=eq q j:=eq_of_heq ((Sigma.mk.inj_iff.mp hh).2)
  exact congrArg (Sigma.mk q) ((eq q).injective heq)⟩
 let A:=(mpy s t z).submatrix id e
 have htri:A.BlockTriangular (fun r=>r.1):=by
  intro i j hij
  change mpy s t z i (e j)=0
  have hlt:(e j).1.val< i.1.val:=hij
  simp[mpy,not_le_of_gt hlt]
 refine⟨e, ?_⟩
 change A.det≠0
 rw[htri.det_fintype]
 apply Finset.prod_ne_zero_iff.mpr
 intro q _
 let f:Fin (mpo s.B s.J t.val q.val) ≃ {r:Pivot s t // r.1=q}:=
  Equiv.ofBijective (fun j=>⟨⟨q,j⟩,rfl⟩) (by
   constructor
   · intro i j hh
     exact eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg Subtype.val hh)).2)
   · rintro ⟨⟨q',j⟩,hq⟩
     change q'=q at hq
     subst q'
     exact⟨j,rfl⟩)
 rw[←Matrix.det_submatrix_equiv_self f]
 have hblock:((A.toSquareBlock (fun r=>r.1) q).submatrix f f) =
   (mpk (R:=R) (moV s t) (moC s.B s.J t.val q.val)
    (mpj s t q)).submatrix id (eq q):=by
  ext i j
  have hj:=((mo5 s t q (eq q j).val (eq q j).isLt).1).trans (min_le_left _ _)
  change mpy s t z ⟨q,i⟩ ⟨q,eq q j⟩ =
   ((moV s t+(eq q j).val).choose i.val:R)
  simp[mpy,moE,hj]
 rw[hblock]
 exact hEq q
set_option maxHeartbeats 600000 in
theorem moA(F:Type)[Field F](s:Shape)(t:Offset s)(a b c:F)
  (hb:b≠0):
  mnT (mpy s t (mpi a b c)) (mpg s.B s.J t.val):=by
 let δ:=mpg s.B s.J t.val
 let N:(Polynomial F):=C a*Polynomial.X
 let D:(Polynomial F):=C b+C c*Polynomial.X
 let f:=algebraMap (Polynomial F) (mn0 F)
 have hc (u:F):f (C u)=algebraMap F (mn0 F) u:=
  (IsScalarTower.algebraMap_apply F (Polynomial F) (mn0 F) u).symm
 have hD:D≠0:=by
  intro hz
  apply hb
  simpa[D] using congrArg (fun p:(Polynomial F)=>p.coeff 0) hz
 have hDf:f D≠0:=by
  simpa only[f,map_zero] using (IsFractionRing.injective (Polynomial F) (mn0 F)).ne hD
 have hz:mpi a b c=f N/f D:=by
  simp only[mpi,N,D,map_mul,map_add,hc]
  rfl
 have hNdeg:N.natDegree≤1:=
  (Polynomial.natDegree_mul_le (p:=C a) (q:=Polynomial.X)).trans (by simp)
 have hDdeg:D.natDegree≤1:=by
  unfold D
  rw[Polynomial.natDegree_C_add]
  exact Polynomial.natDegree_mul_le.trans (by simp)
 refine⟨mpe s t _,f D^δ,pow_ne_zero _ hDf, ?_⟩
 intro e
 let d:=mo8 e
 let m:=((mpy s t (1:F)).submatrix id e).det
 have hd:d≤δ:=mo9 e
 let g:=C m*N^d*D^(δ-d)
 refine⟨g, ?_, ?_⟩
 · have hNd:(N^d).natDegree≤d:=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left d hNdeg)
   have hDd:(D^(δ-d)).natDegree≤δ-d:=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (δ-d) hDdeg)
   have hg:=Polynomial.natDegree_mul_le (p:=C m*N^d) (q:=D^(δ-d))
   have hm:=Polynomial.natDegree_mul_le (p:=C m) (q:=N^d)
   rw[Polynomial.natDegree_C,zero_add] at hm
   change (C m*N^d*D^(δ-d)).natDegree≤δ
   omega
 · have hmapped:((mpy s t (1:F)).submatrix id e).map (algebraMap F (mn0 F)) =
     (mpy s t (1:mn0 F)).submatrix id e:=by
    ext i j
    simp only[Matrix.map_apply,Matrix.submatrix_apply,mpy,apply_ite,map_zero,
     map_mul,map_natCast,map_pow,map_one]
    split_ifs<;>rfl
   have hm:f (C m)=((mpy s t (1:mn0 F)).submatrix id e).det:=by
    rw[hc]
    change (algebraMap F (mn0 F)) ((mpy s t (1:F)).submatrix id e).det=_
    rw[RingHom.map_det]
    exact congrArg Matrix.det hmapped
   have hpow:f D^δ*(f N/f D)^d=f N^d*f D^(δ-d):=by
    calc
     _=f N^d*(f D^δ/f D^d):=by rw[div_pow];ring
     _=_:=by
      congr 1
      apply(div_eq_iff (pow_ne_zero _ hDf)).2
      rw[←pow_add,Nat.sub_add_cancel hd]
   rw[mpb,hz]
   change f (C m*N^d*D^(δ-d)) =
    f D^δ*(((mpy s t (1:mn0 F)).submatrix id e).det*(f N/f D)^d)
   rw[map_mul,map_mul,map_pow,map_pow,hm,mul_left_comm (f D^δ),hpow]
   ac_rfl
end
section
open dZW (ke9)
open kbE l2I
open scoped BigOperators Matrix Polynomial
open l2I (l7U l68 l8f)
private def dYC(F:Type)[Field F](side:Fin 2):(Polynomial F) →+* kbN F:=
 (algebraMap (Seed F) (kbN F)).comp (Polynomial.toMvPolynomial side).toRingHom
private def moX(F:Type)[Field F](side:Fin 2):
  mn0 F →+* kbN F:=
 IsFractionRing.lift (g:=dYC F side)
  ((IsFractionRing.injective (Seed F) (kbN F)).comp
   (Polynomial.toMvPolynomial_injective side))
private theorem moY{F:Type} [Field F](side:Fin 2)(g:(Polynomial F)):
  moX F side (algebraMap (Polynomial F) (mn0 F) g) =
   algebraMap (Seed F) (kbN F) (g.toMvPolynomial side):=by
 rw[moX,IsFractionRing.lift_algebraMap]
 rfl
private theorem mo0{F:Type} [Field F](side:Fin 2)(a:F):
  moX F side (algebraMap F (mn0 F) a) =
   algebraMap F (kbN F) a:=by
 rw[IsScalarTower.algebraMap_apply F (Polynomial F) (mn0 F),moY]
 change algebraMap (Seed F) (kbN F) ((Polynomial.C a).toMvPolynomial side)=_
 rw[Polynomial.toMvPolynomial_C]
 exact(IsScalarTower.algebraMap_apply F (Seed F) (kbN F) a).symm
private theorem moZ{F:Type} [Field F](side:Fin 2)(a b c:F):
  moX F side (mpi a b c)=residue side a b c:=by
 simp only[mpi,residue,map_div₀,map_add,map_mul,mo0,
  moY,Polynomial.toMvPolynomial_X]
def mpA{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:dQB s t→(Polynomial F)):l2Y F →ₗ[F] Seed F:=
 ∑u,(v u).toMvPolynomial side•input α u
theorem mpB{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:dQB s t→(Polynomial F))(P:l2Y F):
  mpA α side v P= ∑u,(v u).toMvPolynomial side*input α u P:=by
 simp only[mpA,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
theorem mqC{F:Type} [Field F](side:Fin 2)(p:(Polynomial F)):
  (p.toMvPolynomial side).degreeOf (ke9 side)≤0 ∧
  (p.toMvPolynomial side).totalDegree≤p.natDegree:=by
 classical
 have hsum:p.toMvPolynomial side =
   ∑k∈p.support,MvPolynomial.C (p.coeff k)*MvPolynomial.X side^k:=by
  conv_lhs=>rw[p.as_sum_support_C_mul_X_pow]
  simp only[map_sum,map_mul,map_pow,Polynomial.toMvPolynomial_C,
   Polynomial.toMvPolynomial_X]
 have hne:ke9 side≠side:=by fin_cases side<;>decide
 rw[hsum]
 constructor
 · refine(MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _=> ?_)
   refine(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
   simpa[MvPolynomial.degreeOf_X_of_ne hne] using
    MvPolynomial.degreeOf_pow_le (ke9 side) (MvPolynomial.X (R:=F) side) k
 · apply MvPolynomial.totalDegree_finsetSum_le
   intro k hk
   refine(MvPolynomial.totalDegree_mul _ _).trans ?_
   rw[MvPolynomial.totalDegree_C,zero_add]
   exact((MvPolynomial.totalDegree_pow (MvPolynomial.X (R:=F) side) k).trans
    (by simp)).trans (Polynomial.le_natDegree_of_mem_supp k hk)
theorem mpC{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:dQB s t→(Polynomial F)){d:ℕ}
  (hd:∀u,(v u).natDegree≤d){P:l2Y F}(hP:l2W s P):
  l2V s.U d side (mpA α side v P):=by
 rw[mpB]
 apply l8f
 intro u
 let f:=(v u).toMvPolynomial side
 let g:=input α u P
 have hf:=mqC side (v u)
 have hg:g.totalDegree≤ s.U:=l7U s α P hP _ _ _
 have hother:(f*g).degreeOf (ke9 side)≤ s.U:=by
  refine(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  exact(Nat.add_le_add hf.1 ((MvPolynomial.degreeOf_le_totalDegree g _).trans hg)).trans_eq
   (Nat.zero_add _)
 have htotal:(f*g).totalDegree≤ s.U+d:=
  (MvPolynomial.totalDegree_mul _ _).trans
   ((Nat.add_le_add (hf.2.trans (hd u)) hg).trans_eq (Nat.add_comm _ _))
 intro e he
 have hMem:e∈(f*g).support:=MvPolynomial.mem_support_iff.mpr he
 refine⟨(MvPolynomial.le_degreeOf_of_mem_support _ hMem).trans hother, ?_⟩
 rw[←l68 side e]
 exact(show dZW.l67 e≤_ from MvPolynomial.le_totalDegree hMem).trans htotal
theorem mpD{F:Type} [Field F]{s:Shape}(t:Offset s)
  (α:F)(side:Fin 2)(a b c:F)(P:l2Y F)
  (Q:Matrix (Pivot s t) (dQB s t) (Polynomial F))
  (L:Matrix (Pivot s t) (Pivot s t) (mn0 F))
  (hL:mpy s t (mpi a b c)=L*Q.map (algebraMap (Polynomial F) (mn0 F)))
  (hz:∀r,mpA α side (Q r) P=0):
  mpy s t (residue side a b c) *ᵥ
   (fun u=>algebraMap (Seed F) (kbN F) (input α u P))=0:=by
 let f:=moX F side
 let V:dQB s t→kbN F:=fun u=>algebraMap (Seed F) (kbN F) (input α u P)
 let Q':Matrix (Pivot s t) (dQB s t) (kbN F):=Q.map (dYC F side)
 have hM:(mpy s t (mpi a b c)).map f=mpy s t (residue side a b c):=by
  ext r u
  simp only[Matrix.map_apply,mpy,f,apply_ite,map_zero,map_mul,map_natCast,
   map_pow,moZ]
  split_ifs<;>rfl
 have hQ:(Q.map (algebraMap (Polynomial F) (mn0 F))).map f=Q':=by
  ext r u
  exact moY side (Q r u)
 have hV:Q' *ᵥ V=0:=by
  funext r
  change (∑u,algebraMap (Seed F) (kbN F) ((Q r u).toMvPolynomial side) *
   algebraMap (Seed F) (kbN F) (input α u P))=0
  have hh:=congrArg (algebraMap (Seed F) (kbN F)) (hz r)
  simpa only[mpB,map_sum,map_mul,map_zero] using hh
 change mpy s t (residue side a b c) *ᵥ V=0
 rw[←hM,hL,Matrix.map_mul,hQ, ←Matrix.mulVec_mulVec,hV,Matrix.mulVec_zero]
end
section
open kbE l2I
open mn1 (moC)
open scoped BigOperators Matrix Polynomial
def c1:Prop:=
 ∀(F:Type) [Field F] (s:Shape) (α:F) (z:kbN F),
  (∀(t:Offset s)(q:Grade s),
   mob (kbN F) (moV s t) (moC s.B s.J t.val q.val)
    (mpj s t q)) →
  ∀P:l2Y F,l2W s P →
   (∀t:Offset s,mpy s t z *ᵥ
    (fun u=>algebraMap (Seed F) (kbN F) (input α u P))=0) →
   ∀(q:Grade s) (k:l2y s q.val),
    (Polynomial.X (R:=kbN F))^(s.B+s.J) ∣
     l8g s q.val (l5x s α z P q) k
def c2:Prop:=
 ∀(F ι κ:Type) [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
  (M:Matrix ι κ (mn0 F))(D:ℕ),mnT M D →
  ∃(Q:Matrix ι κ (Polynomial F)) (L:Matrix ι ι (mn0 F)) (d:ι→ℕ),
   M=L*Q.map (algebraMap (Polynomial F) (mn0 F)) ∧
   (∀r u,(Q r u).natDegree≤d r)∧(∑r,d r)≤D
theorem dIQ(hLocal:c1)(hBasis:c2):
  mn1.c1:=by
 classical
 intro F _ _ s _ H lift α side a b c hH _ hb hz
 have hRows (t:Offset s):=
  hBasis F (Pivot s t) (dQB s t) _ _ (moA F s t a b c hb)
 choose Q L d hL hdeg hsum using hRows
 let lAZ (t:Offset s) (r:Pivot s t):=mpA α side (Q t r)
 let e:=mqw s
 refine⟨fun k=>d (e k).1 (e k).2,mqx s d hsum,
  fun k=>lAZ (e k).1 (e k).2, ?_, ?_⟩
 · intro k P hP
   exact mpC α side _ (hdeg _ _) hP
 · intro P hP hzero
   have ht (t:Offset s) (r:Pivot s t):lAZ t r P=0:=by
    let testAt (k:Σ t:Offset s,Pivot s t):=lAZ k.1 k.2 P
    have hk:testAt (e (e.symm ⟨t,r⟩))=0:=hzero (e.symm ⟨t,r⟩)
    rw[e.apply_symm_apply] at hk
    exact hk
   let z:=residue side a b c
   have hslots:=hLocal F s α z
    (fun t q=>mpm (kbN F) (moV s t)
     (moC s.B s.J t.val q.val) (mpj s t q)) P hP
    (fun t=>mpD t α side a b c P (Q t) (L t) (hL t) (ht t))
   have hd:=l2K.proof F s (l5x s α z P) hslots
   rw[←l2J.proof F s α z P hP] at hd
   exact l7V H lift α z (s.B+s.J) P hH hz
    (l5u α z (s.B+s.J) P hd)
end
end
end mn2
section
namespace mn3
noncomputable section
open Polynomial Matrix
open a6C (Shape)
open kbE l2I mn2
open mn1 (moC mpo)
open scoped BigOperators Matrix Polynomial
open l2H (l3H)
private abbrev mnW(s:Shape)(t:Offset s)(q:Grade s):=
 Fin (moC s.B s.J t.val q.val)
private theorem mqJ{A D M:Type} [Fintype A][Fintype D][AddCommMonoid M]
  (e:A ↪ D)(f:D→M)(h:∀d,(∀a,e a≠d)→f d=0):
  ∑d,f d= ∑a,f (e a):=by
 classical
 rw[←Finset.sum_map Finset.univ e]
 symm
 apply Finset.sum_subset (Finset.subset_univ _)
 intro d _ hd
 exact h d fun a ha=>hd (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩)
private theorem moI(s:Shape)(t:Offset s)(q:Grade s)(j:ℕ)
  (hj:j≤ min q.val s.J)(hfirst:moV s t≤j)
  (hx:t.val+j-s.J<s.B+s.J):
  j-moV s t< moC s.B s.J t.val q.val:=by
 have ht:=t.isLt
 have hhigh:j≤ s.B+2*s.J-1-t.val:=by omega
 have hmin:=le_min (hj.trans (min_le_left _ _))
  (le_min (hj.trans (min_le_right _ _)) hhigh)
 change j-moV s t< min q.val (min s.J (s.B+2*s.J-1-t.val))+1 -
  moV s t
 omega
private theorem moD(s:Shape)(t:Offset s){q q':Grade s}
  (h:q.val≤q'.val):
  moC s.B s.J t.val q.val≤ moC s.B s.J t.val q'.val:=by
 unfold moC
 exact Nat.sub_le_sub_right (Nat.add_le_add_right (min_le_min_right _ h) 1) _
private def mo2(s:Shape)(q:Grade s):Shift s q ↪ Grade s where
 toFun p:=⟨q.val+p.val,by
  have hq:=q.isLt
  have hp:=p.isLt
  omega⟩
 inj' _ _ h:=Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def mqG(s:Shape)(t:Offset s)(q:Grade s):
  mnW s t q ↪ l2y s q.val where
 toFun a:=⟨moV s t+a.val,
  Nat.lt_succ_of_le (mo5 s t q a.val a.isLt).1⟩
 inj' _ _ h:=Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def mqO{F:Type} [Field F]{s:Shape}
  (α:F)(z:kbN F)(P:l2Y F)(q:Grade s)(j x:ℕ):kbN F:=
 ∑p:Shift s q,
  (((q.val-j+p.val).choose (q.val-j):kbN F)*z^p.val) *
   algebraMap (Seed F) (kbN F) (l5d α j (q.val-j+p.val) x P)
private theorem mo7{F:Type} [Field F](s:Shape)
  (α:F)(z:kbN F)(P:l2Y F)(q:Grade s)(j:l2y s q.val)
  (x:ℕ):
  (l5x s α z P q j).coeff x=mqO α z P q j.val x:=by
 simp only[l5x,finsetSum_coeff,coeff_C_mul,coeff_map,l5b,
  mqO,l5e]
private theorem mpu{F:Type} [Field F](s:Shape)(t:Offset s)
  (α:F)(z:kbN F)(P:l2Y F)(q:Grade s)
  (i:Fin (mpo s.B s.J t.val q.val)):
  (mpy s t z *ᵥ
    (fun u=>algebraMap (Seed F) (kbN F) (input α u P))) ⟨q,i⟩ =
   ∑a:mnW s t q,((moV s t+a.val).choose i.val:kbN F) *
    mqO α z P q (moV s t+a.val)
     (t.val+(moV s t+a.val)-s.J):=by
 classical
 rw[Matrix.mulVec,dotProduct,Fintype.sum_sigma]
 let f (q':Grade s) (a:mnW s t q'):=
  mpy s t z ⟨q,i⟩ ⟨q',a⟩ *
   algebraMap (Seed F) (kbN F) (input α ⟨q',a⟩ P)
 change (∑q', ∑a,f q' a)=_
 rw[mqJ (mo2 s q) (fun q'=> ∑a,f q' a)]
 · simp only[mqO,Finset.mul_sum]
   rw[Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro p _
   let q':=mo2 s q p
   have hqq:q.val≤q'.val:=Nat.le_add_right _ _
   let e:mnW s t q ↪ mnW s t q':=
    Fin.castLEEmb (moD s t hqq)
   change (∑a,f q' a)=_
   rw[mqJ e (f q')]
   · apply Finset.sum_congr rfl
     intro a _
     let j:=moV s t+a.val
     have hj:j≤q.val:=(mo5 s t q a.val a.isLt).1.trans (min_le_left _ _)
     have hp:q'.val-q.val=p.val:=by
      change q.val+p.val-q.val=p.val
      omega
     have hOrd:q'.val-j=q.val-j+p.val:=by
      change q.val+p.val-j=q.val-j+p.val
      omega
     change (if q.val≤q'.val∧j≤q.val then
      ((j.choose i.val:kbN F)*((q'.val-j).choose (q.val-j):kbN F)) *
       z^(q'.val-q.val) else 0) *
       algebraMap (Seed F) (kbN F)
        (l5d α j (q'.val-j) (t.val+j-s.J) P)=_
     rw[ite_eq_left ⟨hqq,hj⟩,hp,hOrd]
     simp only[j,mul_assoc]
   · intro a ha
     have hj:¬ moV s t+a.val≤q.val:=by
      intro hj
      have hb:=mo5 s t q' a.val a.isLt
      have hi:=moI s t q (moV s t+a.val)
       (le_min hj (hb.1.trans (min_le_right _ _))) (Nat.le_add_right _ _) hb.2
      have ha':a.val< moC s.B s.J t.val q.val:=by omega
      exact ha ⟨a.val,ha'⟩ (Fin.ext rfl)
     simp[f,mpy,moE,hj]
 · intro q' h
   have hl:¬ q.val≤q'.val:=by
    intro hqq
    have hq':=q'.isLt
    let p:Shift s q:=⟨q'.val-q.val,by omega⟩
    exact h p (Fin.ext (by change q.val+(q'.val-q.val)=q'.val;omega))
   apply Finset.sum_eq_zero
   intro a _
   have hz:mpy s t z ⟨q,i⟩ ⟨q',a⟩=0:=by
    unfold mpy
    exact ite_eq_right (fun h=>hl h.1)
   simp only[f,hz,zero_mul]
private theorem moB{F:Type} [Field F](s:Shape)(t:Offset s)
  (α:F)(z:kbN F)(P:l2Y F)(q:Grade s)
  (k:l2y s q.val)(l:ℕ)(hl:l<s.B+s.J)
  (ht:t.val+q.val+k.val=l+s.J):
  (l8g s q.val (l5x s α z P q) k).coeff l =
   ∑a:mnW s t q,((moV s t+a.val).choose k.val:kbN F) *
    mqO α z P q (moV s t+a.val)
     (t.val+(moV s t+a.val)-s.J):=by
 classical
 rw[l3H,mqJ (mqG s t q)]
 · apply Finset.sum_congr rfl
   intro a _
   let j:=moV s t+a.val
   have hj:=(mo5 s t q a.val a.isLt).1.trans (min_le_left _ _)
   have hshift:q.val-j+k.val≤l:=by
    have hfirst:s.J≤t.val+j:=by
     dsimp[j,moV]
     omega
    omega
   have hx:l-(q.val-j+k.val)=t.val+j-s.J:=by omega
   change (if k.val≤j∧q.val-j+k.val≤l then
    (j.choose k.val:kbN F)*(l5x s α z P q (mqG s t q a)).coeff
     (l-(q.val-j+k.val)) else 0)=_
   by_cases hk:k.val≤j
   · rw[ite_eq_left ⟨hk,hshift⟩,hx,mo7]
     rfl
   · change _=(j.choose k.val:kbN F) *
      mqO α z P q j (t.val+j-s.J)
     rw[ite_eq_right (fun h=>hk h.1),Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.cast_zero,zero_mul]
 · intro j hj
   split_ifs with h
   · exfalso
     have hjmin:j.val≤ min q.val s.J:=Nat.lt_succ_iff.mp j.isLt
     have hjq:=hjmin.trans (min_le_left _ _)
     have hshift:=h.2
     have hfirst:moV s t≤j.val:=by unfold moV;omega
     have hx:t.val+j.val-s.J<s.B+s.J:=by omega
     let a:mnW s t q:=⟨j.val-moV s t,moI s t q j.val hjmin hfirst hx⟩
     apply hj a
     apply Fin.ext
     change moV s t+(j.val-moV s t)=j.val
     omega
   · rfl
private theorem mpn{E:Type} [Field E]{a n h:ℕ}
  (hs:mob E a n h)(v:Fin n→E)
  (hv:∀r,(∑j,mpk a n h r j*v j)=0)(k:ℕ)(hk:k<h):
  (∑j:Fin n,((a+j.val).choose k:E)*v j)=0:=by
 obtain⟨w,hw⟩:=hs k hk
 simp only[hw,Finset.sum_mul,mul_assoc]
 rw[Finset.sum_comm]
 simp only[←Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
theorem proof:mn2.c1:=by
 intro F _ s α z hs P _ hm q k
 apply Polynomial.X_pow_dvd_iff.mpr
 intro l hl
 by_cases ht:q.val+k.val≤l+s.J
 · let t:Offset s:=⟨l+s.J-(q.val+k.val),by omega⟩
   have ht':t.val+q.val+k.val=l+s.J:=by dsimp[t];omega
   have hk:k.val< mpj s t q:=by unfold mpj;omega
   rw[moB s t α z P q k l hl ht']
   let v (j:mnW s t q):=
    mqO α z P q (moV s t+j.val) (t.val+(moV s t+j.val)-s.J)
   apply mpn (hs t q) v _ k.val hk
   intro r
   have hr:=congrFun (hm t) (⟨q,r⟩:Pivot s t)
   rw[mpu] at hr
   exact hr
 · rw[l3H]
   apply Finset.sum_eq_zero
   intro j _
   have hj:j.val≤ min q.val s.J:=Nat.lt_succ_iff.mp j.isLt
   have hjq:=hj.trans (min_le_left _ _)
   have hjJ:=hj.trans (min_le_right _ _)
   have hn:¬ q.val-j.val+k.val≤l:=by omega
   simp[hn]
end
end mn3
end
section
namespace mn4
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable{F ι κ:Type} [Field F][Fintype ι][DecidableEq ι][Fintype κ]
local notation "K" => mn2.mn0 F
local notation "φ" => algebraMap (Polynomial F) K
private theorem moN{R:Type} [CommRing R]
  (Q:Matrix ι κ R)(T:Matrix κ ι R):
  (Q*T).det= ∑f:ι→κ,(∏j,T (f j) j)*(Q.submatrix id f).det:=by
 classical
 calc
  (Q*T).det= ∑f:ι→κ, ∑σ:Equiv.Perm ι,
    (↑↑(Equiv.Perm.sign σ):R) * ∏i,Q (σ i) (f i)*T (f i) i:=by
   simp only[Matrix.det_apply',Matrix.mul_apply,Finset.prod_univ_sum,
    Finset.mul_sum,Fintype.piFinset_univ]
   rw[Finset.sum_comm]
  _=_:=by
   apply Finset.sum_congr rfl
   intro f _
   simp only[Matrix.det_apply',Finset.mul_sum,Matrix.submatrix_apply,id_eq,
    Finset.prod_mul_distrib,mul_comm,mul_assoc]
private theorem mqz(Q:Matrix ι κ (Polynomial F))(T:Matrix κ ι (Polynomial F))
  (hQT:Q*T=1)(t:K)
  (h:∀f:ι→κ, ∃g:(Polynomial F),φ g=t*φ (Q.submatrix id f).det):
  ∃g:(Polynomial F),φ g=t:=by
 classical
 choose g hg using h
 refine⟨∑f:ι→κ,(∏j,T (f j) j)*g f, ?_⟩
 have hh:=moN Q T
 rw[hQT,Matrix.det_one] at hh
 have he:=congrArg φ hh
 simp only[map_one,map_sum,map_mul] at he
 simp only[map_sum,map_mul,hg]
 calc
  _=t * ∑f:ι→κ,φ (∏j,T (f j) j)*φ (Q.submatrix id f).det:=by
   rw[Finset.mul_sum]
   exact Finset.sum_congr rfl fun f _=>mul_left_comm _ _ _
  _=t:=by rw[←he,mul_one]
theorem mpa(M:Matrix ι κ K)(D:ℕ)
  (Q:Matrix ι κ (Polynomial F))(T:Matrix κ ι (Polynomial F))(L:Matrix ι ι K)
  (hQT:Q*T=1)(hM:M=L*Q.map φ)(hb:mn2.mnT M D)
  (e:ι ↪ κ)(he:(Q.submatrix id e).det≠0):
  (Q.submatrix id e).det.natDegree≤D:=by
 classical
 obtain⟨⟨e₀,he₀⟩,scale,hscale,hminors⟩:=hb
 have amJ (f:ι→κ):
   (M.submatrix id f).det=L.det*φ (Q.submatrix id f).det:=by
  rw[hM,Matrix.submatrix_mul _ _ id id f Function.bijective_id,
   Matrix.submatrix_id_id,Matrix.det_mul,RingHom.map_det]
  rfl
 have hL:L.det≠0:=by
  intro hz
  exact he₀ (by rw[amJ,hz,zero_mul])
 have hall (f:ι→κ):∃g:(Polynomial F),φ g=(scale*L.det)*φ (Q.submatrix id f).det:=by
  by_cases hf:Function.Injective f
  · let e':ι ↪ κ:=⟨f,hf⟩
    obtain⟨g,_,hg⟩:=hminors e'
    change φ g=scale*(M.submatrix id f).det at hg
    rw[amJ, ←mul_assoc] at hg
    exact⟨g,hg⟩
  · obtain⟨i,j,hij,hne⟩:=Function.not_injective_iff.mp hf
    have hz:(Q.submatrix id f).det=0:=
     Matrix.det_zero_of_column_eq hne (fun u=>congrArg (Q u) hij)
    exact⟨0,by rw[hz,map_zero,mul_zero]⟩
 obtain⟨p,hp⟩:=mqz Q T hQT (scale*L.det) hall
 have hp0:p≠0:=by
  intro hz
  exact(mul_ne_zero hscale hL) (by rw[←hp,hz,map_zero])
 obtain⟨g,hg,hge⟩:=hminors e
 have hmul:g=p*(Q.submatrix id e).det:=by
  apply IsFractionRing.injective (Polynomial F) K
  rw[hge,amJ,map_mul,hp,mul_assoc]
 rw[hmul,Polynomial.natDegree_mul hp0 he] at hg
 exact(Nat.le_add_left _ _).trans hg
end
end mn4
end
end
section
namespace mn4
open scoped BigOperators
theorem proof:mn2.c2:=by
 intro F ι κ _ _ _ _ M D hM
 obtain⟨Q,T,L,d,hQT,hL,hdeg,hlead⟩:=
  moT M (moU M hM.1)
 obtain⟨e,he,hd⟩:=moS Q d hdeg hlead
 exact⟨Q,L,d,hL,hdeg,hd.trans (mpa M D Q T L hQT hL hM e he)⟩
end mn4
end
end
section
namespace mn5
open Finset
open a6C (Shape lGd)
open mn1 (mnE)
open scoped BigOperators
open mdq (mds)
private def fCy(m J q j:ℕ):ℕ:=m+min q J-(q+2*j)
private def mqR(k i:ℕ):ℕ:=
 k*(k+1)+(6*k+2)*i+8*i*i
def mqE(k J:ℕ):ℕ:=
 3*(J+1)*k*(k+1)+3*(3*k+1)*J*(J+1)+4*J*(J+1)*(2*J+1)
private theorem mqT(d:ℕ):
  2*(∑i∈range d,(d-i))=d*(d+1):=by
 induction d with
 | zero=>simp
 | succ d ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,mul_add,ih]
  ring
private theorem mqK(k J:ℕ):
  3*(∑i∈range (J+1),mqR k i)=mqE k J:=by
 induction J with
 | zero=>simp[mqR,mqE,mul_assoc]
 | succ J ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold mqR mqE
  ring
private theorem mqS{m B J j:ℕ}(hm:2*J≤ m)
  (hB:m+J≤B+1)(hj:j≤J):
  2*(∑q∈Ico j (B+1),fCy m J q j)=mqR (m-2*J) (J-j):=by
 let d:=m-2*j
 have hhead:(∑q∈Ico j J,fCy m J q j)=(J-j)*d:=by
  calc
   _= ∑_q∈Ico j J,d:=by
    apply sum_congr rfl
    intro q hq
    unfold fCy
    rw[min_eq_left (mem_Ico.mp hq).2.le]
    dsimp[d]
    omega
   _=_:=by simp[Nat.card_Ico]
 have htail:(∑q∈Ico J (B+1),fCy m J q j) =
   ∑i∈range d,(d-i):=by
  rw[sum_Ico_eq_sum_range]
  calc
   _= ∑i∈range (B+1-J),(d-i):=by
    apply sum_congr rfl
    intro i _
    unfold fCy
    rw[min_eq_right (by omega:J≤J+i)]
    dsimp[d]
    omega
   _=_:=by
    symm
    apply sum_subset (range_mono (show d≤B+1-J by dsimp[d];omega))
    intro i _ hi
    have hdi:d≤ i:=by simpa only[mem_range,not_lt] using hi
    exact Nat.sub_eq_zero_of_le hdi
 rw[←sum_Ico_consecutive (fCy m J · j) hj (show J≤B+1 by omega),
  hhead,htail,mul_add,mqT]
 have hd:d=(m-2*J)+2*(J-j):=by dsimp[d];omega
 rw[hd]
 unfold mqR
 ring
theorem mqF(s:Shape)(hm:2*s.J≤ s.m)(hB:s.m+s.J≤ s.B+1):
  6*mnE s=262144*mqE (s.m-2*s.J) s.J:=by
 change 6*(262144*lGd s (fun q j=>fCy s.m s.J q j))=_
 unfold lGd
 rw[mds]
 let f (j:ℕ):= ∑q∈Ico j (s.B+1),fCy s.m s.J q j
 let k:=s.m-2*s.J
 change 6*(262144*(∑j∈range (s.J+1),f j))=262144*mqE k s.J
 calc
  _=262144*(3*(2 * ∑j∈range (s.J+1),f j)):=by ring
  _=262144*(3 * ∑j∈range (s.J+1),mqR k (s.J-j)):=by
   rw[mul_sum]
   refine congrArg (fun n:ℕ=>262144*(3*n)) (sum_congr rfl fun j hj=> ?_)
   exact mqS hm hB (Nat.lt_succ_iff.mp (mem_range.mp hj))
  _=_:=by
   have hreflect:(∑j∈range (s.J+1),mqR k (s.J-j)) =
     ∑j∈range (s.J+1),mqR k j:=by
    simpa only[Nat.add_sub_cancel] using sum_range_reflect (mqR k) (s.J+1)
   rw[hreflect,mqK]
end mn5
end
namespace mn6
section
open mnl (mnj)
def aOe(a q:ℕ):ℕ:=q+1-a
def low(J t:ℕ):ℕ:=J-t
def high(B J t:ℕ):ℕ:=min J (B+2*J-1-t)
def width(B J t:ℕ):ℕ:=high B J t+1-low J t
def edge(B J t:ℕ):ℕ:=B+2*J-t
def bm1(B J t:ℕ):ℕ:=
 min (width B J t) ((edge B J t-low J t+1)/2)
def mpF(n a b:ℕ):ℕ:=
 6*n*a*b+3*(a+b)*n*(n-1)+n*(n-1)*(2*(n-1)+1)
def mpJ(N a:ℕ):ℕ:=
 let n:=N-a
 3*n*(n+1)
def mpL(N a:ℕ):ℕ:=mpF (N-a) a 1
def mpK(N k a:ℕ):ℕ:=
 let s:=max (k+1) a
 mpF (N-s) (s-k) (s+1-a)
def mpq(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 let a:=low J t
 let e:=edge B J t
 let h:=bm1 B J t
 stat a+stat (e+1)-(stat (a+h)+stat (e+1-h))
def moG(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 let a:=low J t
 stat a-stat (a+width B J t)
def mpp(B J t:ℕ):ℕ:=mpq B J t (mpJ (B+1))
def mps(B J t:ℕ):ℕ:=mpq B J t (mpL (B+1))
def moQ(B J t k:ℕ):ℕ:=moG B J t (mpK (B+1) k)
def mqQ(omitted:ℕ):ℕ→ℕ→ℕ→ℕ
 | 0,lo,_=>lo
 | fuel+1,lo,hi=>
  if lo+1<hi then
   let mid:=(lo+hi)/2
   if mid*(mid+1)≤2*omitted then mqQ omitted fuel mid hi
   else mqQ omitted fuel lo mid
  else lo
def threshold(B J t:ℕ):ℕ:=
 let R:=mpp B J t/6
 let w:=width B J t
 let h:=high B J t
 if R≤w*(B+1-h) then B-(R-1)/w else
  let omitted:=moG B J t (mpJ (B+1))/6-R
  min B (low J t+mqQ omitted 16 0 (w+1))
def mpf(B J t:ℕ):ℕ:=
 let k:=threshold B J t
 (mpp B J t*k+moQ B J t k-mps B J t)/6
def fCI(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>fCI f n+f n
def mox(B J start length:ℕ):ℕ:=
 fCI (fun i=>mpf B J (start+i)) length
def mpc(B J:ℕ):ℕ:=mox B J J (B+J)
end
section
open Finset mn1
private theorem mpG(n a b:ℕ):
  6*(∑i∈range n,(a+i)*(b+i))=mpF n a b:=by
 induction n with
 | zero=>simp[mpF]
 | succ n ih=>
  rw[sum_range_succ,Nat.mul_add,ih]
  cases n with
  | zero=>simp[mpF,Nat.mul_assoc]
  | succ m=>simp only[mpF,Nat.succ_sub_one];ring
private theorem count_sum(n:ℕ):
  6*(∑i∈range n,(i+1))=3*n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[sum_range_succ,Nat.mul_add,ih];ring
theorem mqI(f:ℕ→ℕ)(N s:ℕ)(hz:∀q<s,f q=0):
  (∑q∈range N,f q)= ∑i∈range (N-s),f (s+i):=by
 by_cases h:s≤N
 · conv_lhs=>rw[←Nat.add_sub_of_le h,sum_range_add]
   rw[sum_eq_zero (fun q hq=>hz q (mem_range.mp hq)),zero_add]
 · rw[Nat.sub_eq_zero_of_le (by omega:N≤ s),sum_range_zero]
   exact sum_eq_zero fun q hq=>hz q (by have:=mem_range.mp hq;omega)
theorem mpM(N a:ℕ):
  6*(∑q∈range N,aOe a q)=mpJ N a:=by
 rw[mqI (aOe a) N a (fun q hq=>by unfold aOe;omega)]
 unfold mpJ
 rw[←count_sum]
 congr 1
 exact sum_congr rfl fun i _=>by unfold aOe;omega
private theorem mpO(N a:ℕ):
  6*(∑q∈range N,q*aOe a q)=mpL N a:=by
 rw[mqI (fun q=>q*aOe a q) N a
  (fun q hq=>by rw[show aOe a q=0 by unfold aOe;omega,mul_zero])]
 unfold mpL
 rw[←mpG]
 congr 1
 exact sum_congr rfl fun i _=>by
  rw[show aOe a (a+i)=1+i by unfold aOe;omega]
private theorem mpN(N k a:ℕ):
  6*(∑q∈range N,(q-k)*aOe a q)=mpK N k a:=by
 let s:=max (k+1) a
 have hs₁:k+1≤ s:=le_max_left _ _
 have hs₂:a≤ s:=le_max_right _ _
 have hz (q:ℕ) (hq:q<s):(q-k)*aOe a q=0:=by
  by_cases h:q≤k
  · rw[Nat.sub_eq_zero_of_le h,zero_mul]
  · rw[show aOe a q=0 by dsimp[s,aOe] at *;omega,mul_zero]
 rw[mqI _ N s hz]
 change _=mpF (N-s) (s-k) (s+1-a)
 rw[←mpG]
 congr 1
 exact sum_congr rfl fun i _=>by
  rw[show s+i-k=s-k+i by omega,show aOe a (s+i)=s+1-a+i by unfold aOe;omega]
private theorem moJ(B J t q:ℕ):
  moC B J t q+aOe (low J t+width B J t) q=aOe (low J t) q:=by
 unfold moC aOe width low high
 dsimp only
 omega
private theorem mpv(B J t q:ℕ):
  mpo B J t q+aOe (low J t+bm1 B J t) q +
   aOe (edge B J t+1-bm1 B J t) q =
    aOe (low J t) q+aOe (edge B J t+1) q:=by
 have hc:=moJ B J t q
 let a:=low J t
 let e:=edge B J t
 let w:=width B J t
 let h:=bm1 B J t
 change moC B J t q+aOe (a+w) q=aOe a q at hc
 have hae:a≤e:=by dsimp[a,e,low,edge];omega
 have hh:h=min w ((e-a+1)/2):=rfl
 have hp:mpo B J t q=min (moC B J t q) (e-q):=by
  unfold mpo
  rw[show B+2*J-(t+q)=e-q by dsimp[e,edge];omega]
 change mpo B J t q+aOe (a+h) q+aOe (e+1-h) q =
  aOe a q+aOe (e+1) q
 simp only[aOe] at hc ⊢
 by_cases hq:q<a+h
 · omega
 · by_cases hq':q<e+1-h
   · omega
   · omega
private theorem mpw(B J t:ℕ)(f stat:ℕ→ℕ)
  (hs:∀a,stat a=6*(∑q∈range (B+1),f q*aOe a q)):
  6*(∑q∈range (B+1),f q*mpo B J t q)=mpq B J t stat:=by
 unfold mpq
 simp only[hs]
 have heq:
   (∑q∈range (B+1),(f q*mpo B J t q+f q*aOe (low J t+bm1 B J t) q +
    f q*aOe (edge B J t+1-bm1 B J t) q)) =
   ∑q∈range (B+1),(f q*aOe (low J t) q+f q*aOe (edge B J t+1) q):=by
  apply sum_congr rfl
  intro q _
  simp only[←Nat.mul_add,mpv]
 simp only[sum_add_distrib] at heq
 omega
theorem moK(B J t:ℕ)(f stat:ℕ→ℕ)
  (hs:∀a,stat a=6*(∑q∈range (B+1),f q*aOe a q)):
  6*(∑q∈range (B+1),f q*moC B J t q)=moG B J t stat:=by
 unfold moG
 simp only[hs]
 have heq:
   (∑q∈range (B+1),(f q*moC B J t q+f q*aOe (low J t+width B J t) q)) =
   ∑q∈range (B+1),f q*aOe (low J t) q:=by
  apply sum_congr rfl
  intro q _
  rw[←Nat.mul_add,moJ]
 simp only[sum_add_distrib] at heq
 omega
theorem mpt(B J t:ℕ):
  6*(∑q∈range (B+1),mpo B J t q)=mpp B J t:=by
 simpa only[one_mul,mpp] using
  mpw B J t (fun _=>1) (mpJ (B+1))
   (fun a=>by simpa only[one_mul] using (mpM (B+1) a).symm)
theorem mpx(B J t:ℕ):
  6*(∑q∈range (B+1),q*mpo B J t q)=mps B J t:=
 mpw B J t id (mpL (B+1)) (fun a=>(mpO (B+1) a).symm)
theorem moH(B J t k:ℕ):
  6*(∑q∈range (B+1),(q-k)*moC B J t q)=moQ B J t k:=
 moK B J t (fun q=>q-k) (mpK (B+1) k)
  (fun a=>(mpN (B+1) k a).symm)
private theorem mqL(B J t:ℕ):threshold B J t≤B:=by
 dsimp only[threshold]
 split
 · exact Nat.sub_le _ _
 · exact min_le_left _ _
theorem gbU(B J t:ℕ):mpg B J t≤ mpf B J t:=by
 let k:=threshold B J t
 let R:= ∑q∈range (B+1),mpo B J t q
 let W:= ∑q∈range (B+1),q*mpo B J t q
 let E:= ∑q∈range (B+1),(q-k)*moC B J t q
 have hk:k∈range (B+1):=mem_range.mpr (Nat.lt_succ_of_le (mqL B J t))
 have htop:mo6 B J t R≤R*k+E:=by
  unfold mo6
  exact inf'_le _ hk
 change mo6 B J t R-W ≤
  (mpp B J t*k+moQ B J t k-mps B J t)/6
 rw[←mpt, ←mpx, ←moH]
 change mo6 B J t R-W≤(6*R*k+6*E-6*W)/6
 rw[Nat.mul_assoc, ←Nat.mul_add, ←Nat.mul_sub_left_distrib,Nat.mul_div_cancel_left _ (by decide)]
 exact Nat.sub_le_sub_right htop W
theorem moP(f:ℕ→ℕ)(n:ℕ):fCI f n= ∑t∈range n,f t:=by
 induction n with
 | zero=>simp[fCI]
 | succ n ih=>rw[fCI,sum_range_succ,ih]
private theorem mph(B J t:ℕ)(ht:t<J):mpg B J t=0:=by
 have hp (q:ℕ) (hq:q∈range (B+1)):mpo B J t q=moC B J t q:=by
  have hq':=mem_range.mp hq
  have hc:moC B J t q≤t+1:=by
   dsimp only[moC]
   omega
  exact min_eq_left (hc.trans (by omega))
 unfold mpg
 dsimp only
 apply Nat.sub_eq_zero_of_le
 calc
  _≤(∑q∈range (B+1),mpo B J t q)*0 +
    ∑q∈range (B+1),(q-0)*moC B J t q:=by
   unfold mo6
   exact inf'_le _ (mem_range.mpr (Nat.zero_lt_succ B))
  _=_:=by
   simp only[mul_zero,Nat.sub_zero,zero_add]
   exact sum_congr rfl fun q hq=>congrArg (q * ·) (hp q hq).symm
theorem mo4(B J:ℕ):mo3 B J≤ mpc B J:=by
 rw[mpc,mox,moP,mo3,
  show B+2*J=J+(B+J) by omega,sum_range_add,
  sum_eq_zero (fun t ht=>mph B J t (mem_range.mp ht)),zero_add]
 exact sum_le_sum fun t _=>gbU B J (J+t)
theorem moO{f:ℕ→ℕ}{a b n x y z:ℕ}
  (ha:fCI f a=x)(hb:fCI (fun t=>f (a+t)) b=y)
  (hn:a+b=n)(hz:x+y=z):fCI f n=z:=by
 rw[←hn, ←hz]
 have h:=sum_range_add f a b
 simp only[←moP] at h
 exact h.trans (congrArg₂ (· + ·) ha hb)
theorem moy{B J start next a b n x y z:ℕ}
  (ha:mox B J start a=x)(hb:mox B J next b=y)
  (hs:start+a=next)(hn:a+b=n)(hz:x+y=z):
  mox B J start n=z:=by
 unfold mox at *
 rw[←hs] at hb
 exact moO ha (by simpa only[Nat.add_assoc] using hb) hn hz
end
end mn6
section
namespace mn7
open mn6 (mox moy mpc)
def mnU(B J:ℕ):ℕ→ List (ℕ×ℕ)→ Prop
 | _,[]=>True
 | start,(length,total) :: adu=>
  mox B J start length=total∧mnU B J (start+length) adu
private theorem moz{B J:ℕ}(blocks:List (ℕ×ℕ))(start:ℕ)
  (checked:mnU B J start blocks):
  mox B J start (blocks.map Prod.fst).sum=(blocks.map Prod.snd).sum:=by
 induction blocks generalizing start with
 | nil=>rfl
 | cons head tail ih=>
  obtain⟨length,total⟩:=head
  exact moy checked.1 (ih _ checked.2) rfl rfl rfl
theorem mpd{B J total:ℕ}(blocks:List (ℕ×ℕ))
  (checked:mnU B J J blocks)
  (length_eq:(blocks.map Prod.fst).sum=B+J)
  (a5h:(blocks.map Prod.snd).sum=total):
  mpc B J=total:=by
 rw[mpc, ←length_eq, ←a5h]
 exact moz blocks J checked
end mn7
end
end Merged_UpperBranch1
section Merged_KoalaRectPoleBalance
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace mnZ
noncomputable section
open Polynomial
open dZW kbE kbF
open scoped BigOperators Polynomial
open kbF (kcP l51 kcD kdz kdx)
def Balanced{F:Type} [Field F]{h:ℕ}{H:(Polynomial F)}{lift:(Polynomial (kbN F))}
  (G:l2X h H lift):Prop:=
 ∃e:Fin (2*h) ≃ Fin 2×Fin h, ∀t,G.side t=(e t).1
private theorem mow{h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:dZ0 h)
  (lift:(Polynomial (kbN kbC)))
  (hcentre:∀i α,(kdv D i).eval α=0 →
   ((D.constant i).map kcC).eval α≠0 →
   lift.eval (algebraMap kbC (kbN kbC) α) =
    residue i (-((D.offset i).map kcC).eval α)
     (((D.constant i).map kcC).eval α) (((D.slope i).map kcC).eval α)):
  ∃G:l2X h ((l5R D).map genericPoint) lift,Balanced G:=by
 classical
 let H:=(l5R D).map genericPoint
 have hblocks:H=kdv D 0*kdv D 1:=by
  simp only[H,l5R,Polynomial.map_mul]
 have hmonic (i:Fin 2):(kdv D i).Monic:=(keR hlo D i).monic.map _
 have hdegree (i:Fin 2):(kdv D i).natDegree=h:=
  ((keR hlo D i).monic.natDegree_map _).trans (keR hlo D i).natDegree_eq
 have hsep (i:Fin 2):(kdv D i).Separable:=by
  apply(isCoprime_iff_aeval_ne_zero_of_isAlgClosed kbC kbC _ _).mpr
  intro α
  by_cases he:(kdv D i).eval α=0
  · exact Or.inr (by simpa using kcP hlo hhi D i he)
  · exact Or.inl (by simpa using he)
 let roots (i:Fin 2):=(kdv D i).roots.toFinset
 have hcard (i:Fin 2):Fintype.card (roots i)=h:=by
  rw[Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots (hsep i)),
   ←(IsAlgClosed.splits (kdv D i)).natDegree_eq_card_roots,hdegree]
 let e (i:Fin 2):Fin h ≃ ↥(roots i):=(Fintype.equivFinOfCardEq (hcard i)).symm
 let α (i:Fin 2) (k:Fin h):kbC:=(e i k).val
 have hroot (i:Fin 2) (k:Fin h):(kdv D i).eval (α i k)=0:=
  (mem_roots (hmonic i).ne_zero).mp (Multiset.mem_toFinset.mp (e i k).property)
 let index:Fin (2*h) ≃ Fin 2×Fin h:=finProdFinEquiv.symm
 let side (t:Fin (2*h)):=(index t).1
 let root (t:Fin (2*h)):=α (side t) (index t).2
 have hinj:Function.Injective root:=by
  intro t u htu
  apply index.injective
  have hs:side t=side u:=by
   by_contra hne
   have he:side u=ke9 (side t):=by
    generalize side t=i at hne ⊢
    generalize side u=j at hne ⊢
    fin_cases i<;>fin_cases j<;>simp_all[ke9]
   have ht:=l51 hlo D (side t) (hroot (side t) (index t).2)
   change (kdv D (ke9 (side t))).eval (root t)≠0 at ht
   rw[htu, ←he] at ht
   exact ht (hroot (side u) (index u).2)
  refine Prod.ext hs ?_
  apply(e (side t)).injective
  apply Subtype.ext
  change α (side t) (index t).2=α (side t) (index u).2
  exact htu.trans (by change α (side u) (index u).2=_;rw[hs])
 have hprod (i:Fin 2):kdv D i= ∏k,(Polynomial.X-C (α i k)):=by
  rw[(e i).prod_comp (fun x=>Polynomial.X-C x.val)]
  rw[Finset.prod_coe_sort (roots i) (fun x=>Polynomial.X-C x)]
  have he:(roots i).val=(kdv D i).roots:=
   (Multiset.toFinset_val _).trans (nodup_roots (hsep i)).dedup
  simpa only[Finset.prod,he] using (IsAlgClosed.splits (kdv D i)).eq_prod_roots_of_monic (hmonic i)
 have hvan (t:Fin (2*h)):H.eval (root t)=0:=by
  have he:=hroot (side t) (index t).2
  change (kdv D (side t)).eval (root t)=0 at he
  rw[hblocks,eval_mul]
  rcases (show ∀i:Fin 2,i=0∨i=1 by decide) (side t) with hz | hz
  · rw[hz] at he
    rw[he,zero_mul]
  · rw[hz] at he
    rw[he,mul_zero]
 have hsimple (t:Fin (2*h)):H.derivative.eval (root t)≠0:=by
  have he:=hroot (side t) (index t).2
  change (kdv D (side t)).eval (root t)=0 at he
  have hn:=kcP hlo hhi D (side t) he
  have ho:=l51 hlo D (side t) he
  rw[hblocks,derivative_mul,eval_add,eval_mul,eval_mul]
  rcases (show ∀i:Fin 2,i=0∨i=1 by decide) (side t) with hz | hz
  · rw[hz] at he hn ho
    change (kdv D 1).eval (root t)≠0 at ho
    rw[he,zero_mul,add_zero]
    exact mul_ne_zero hn ho
  · rw[hz] at he hn ho
    change (kdv D 0).eval (root t)≠0 at ho
    rw[he,mul_zero,zero_add]
    exact mul_ne_zero ho hn
 have hfac:H= ∏t,(Polynomial.X-C (root t)):=by
  have h2: ∏t,((Polynomial.X:Polynomial kbC)-C (root t)) =
    ∏p:Fin 2×Fin h,((Polynomial.X:Polynomial kbC)-C (α p.1 p.2)):=
   Fintype.prod_equiv index _ _ (fun t=>rfl)
  rw[h2,Fintype.prod_prod_type,Fin.prod_univ_two,hblocks,hprod 0,hprod 1]
  try rfl
 let G:l2X h H lift:={
  root:=root
  side:=side
  a:=fun t=> -((D.offset (side t)).map kcC).eval (root t)
  b:=fun t=>((D.constant (side t)).map kcC).eval (root t)
  c:=fun t=>((D.slope (side t)).map kcC).eval (root t)
  distinct:=hinj
  factorization:=hfac
  afN:=hvan
  simple:=hsimple
  dNz:=fun t=>kcD hlo D (side t) (hroot (side t) (index t).2)
  l3z:=fun t=>hcentre _ _ (hroot (side t) (index t).2)
   (kcD hlo D (side t) (hroot (side t) (index t).2)) }
 exact⟨G,index,fun _=>rfl⟩
theorem mou{h:ℕ}(hh:0<h)(hp:h<K1.p)
  (D:dZ0 h)(Crt:dZR D):
  ∃E:l2R D Crt,Balanced E.l40:=by
 let B:∀i,kbA D Crt i:=kb6 hh D Crt
 let den:=(B 0).den*(B 1).den
 let num:=C (B 1).den*(B 0).num+C (B 0).den*(B 1).num
 have hden:kgo den≠0:=by
  dsimp only[den]
  rw[map_mul]
  exact mul_ne_zero (B 0).kgl (B 1).kgl
 have hmonic:(l5R D).Monic:=
  (keR hh D 0).monic.mul (keR hh D 1).monic
 obtain⟨G,hG⟩:=mow hh hp D (liftAt genericPoint num den) (by
  intro i α hr hb
  dsimp only[num,den]
  rw[l5r _ _ _ _ _ (kdz (B 0).kgl) (kdz (B 1).kgl)]
  simpa only[Fin.sum_univ_two] using kdx B i α hr hb)
 refine⟨⟨l5R D,num,den,hmonic, ?_,hden, ?_,kdz hden,G⟩,hG⟩
 · rw[l5R,Polynomial.map_mul,keS,keS,kfk]
 · dsimp only[num,den]
   rw[l5r _ _ _ _ _ (B 0).kgl (B 1).kgl,
    (B 0).kgm,(B 1).kgm,l3Y,Fin.sum_univ_two]
end
end mnZ
end Merged_KoalaRectPoleBalance
end Merged_KoalaRectPoleBalance
section Merged_KoalaRectCutoff
section Merged_KoalaRectPosition
section Merged_KoalaRectSource
namespace mnX
noncomputable section
open Polynomial a6C dZW kbE
open K1 (I)
open scoped BigOperators
open dZW (l3q l3r)
def mqo{F:Type} [Field F](U:Fin 2→ℕ)(P:l2Y F):Prop:=
 ∀j i a e,l7r P j i a e≠0→ ∀z,e z≤U z
def mqA{F:Type} [Field F](U:Fin 2→ℕ):Submodule F (l2Y F) where
 carrier:={P | mqo U P}
 zero_mem':=by simp[mqo,l7r]
 add_mem':=by
  intro P Q hP hQ j i a e hne z
  by_contra hb
  have hP0:l7r P j i a e=0:=by
   by_contra hz
   exact hb (hP j i a e hz z)
  have hQ0:l7r Q j i a e=0:=by
   by_contra hz
   exact hb (hQ j i a e hz z)
  apply hne
  change ((((P+Q).coeff j).coeff i).coeff a).coeff e=0
  simp only[Polynomial.coeff_add,AddMonoidAlgebra.coeff_add]
  change l7r P j i a e+l7r Q j i a e=0
  rw[hP0,hQ0,add_zero]
 smul_mem':=by
  intro c P hP j i a e hne z
  apply hP j i a e _ z
  intro hz
  apply hne
  simp[l7r,Polynomial.coeff_smul,show(((P.coeff j).coeff i).coeff a).coeff e=0 from hz]
abbrev mpQ(h:ℕ) (s:Shape) (W:ℕ) (U:Fin 2→ℕ):Submodule L Source:=
 aB9 h s W⊓mqA U
abbrev mp1(h:ℕ) (word:I→ L) (s:Shape) (W:ℕ) (U:Fin 2→ℕ):Submodule L Source:=
 l3R h word s W⊓mqA U
abbrev mpY{h:ℕ} {D:dZ0 h} (Crt:dZR D) (word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):Submodule L Source:=
 complete Crt word s W⊓mqA U
def mp6{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):Submodule FX Jet:=
 Submodule.span FX (l3t '' (mpY Crt word s W U:Set Source))
theorem mp8{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):mp6 Crt word s W U≤l4p Crt word s W:=
 Submodule.span_mono (Set.image_mono inf_le_left)
theorem mp7{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  {s:Shape}{W:ℕ}{U:Fin 2→ℕ}{P:Jet}(hP:P∈mp6 Crt word s W U)
  (j i:ℕ)(z:Fin 2):((P.coeff j).coeff i).degreeOf z≤U z:=by
 classical
 rw[MvPolynomial.degreeOf_eq_sup]
 apply Finset.sup_le
 intro e he
 by_contra hb
 have hsub:mp6 Crt word s W U≤LinearMap.ker (l3q j i e):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨Q,hQ,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply l3r
  intro a
  by_contra hz
  exact hb (hQ.2 j i a e hz z)
 exact(MvPolynomial.mem_support_iff.mp he) (LinearMap.mem_ker.mp (hsub hP))
abbrev mnR(U:Fin 2→ℕ):= ∀z:Fin 2,Fin (U z+1)
def moo{U:Fin 2→ℕ}(e:mnR U):Fin 2 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun z=>(e z).val)
@[simp] theorem moq {U:Fin 2→ℕ} (e:mnR U) (z:Fin 2):
  moo e z=(e z).val:=by simp[moo]
def area(U:Fin 2→ℕ):=(U 0+1)*(U 1+1)
theorem mot(U:Fin 2→ℕ):Fintype.card (mnR U)=area U:=by
 simp[mnR,Fintype.card_pi,Fin.prod_univ_two,area]
theorem moR{U:Fin 2→ℕ}(e:Fin 2 →₀ ℕ)(he:∀z,e z≤U z):
  ∃a:mnR U,moo a=e:=
 ⟨fun z=>⟨e z,Nat.lt_succ_of_le (he z)⟩,by ext z;simp⟩
theorem mos(U:Fin 2→ℕ):Function.Injective (moo (U:=U)):=by
 intro a b h
 funext z
 apply Fin.ext
 simpa using congrArg (fun e:Fin 2 →₀ ℕ=>e z) h
open l2F (l76 l5A l77 l69 l2w l5P l3F)
private abbrev mof(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):=
 Σ q:Fin (s.B+1),Σ j:Fin (min q.val s.J+1),
  Fin (l76 h s W q.val j.val)×mnR U
private def mp9{h:ℕ}{s:Shape}{W:ℕ}{U:Fin 2→ℕ}
  (k:mof h s W U):l2w:=
 (k.2.1.val,k.1.val-k.2.1.val,k.2.2.1.val,moo k.2.2.2)
private theorem mqb(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Function.Injective (mp9 (h:=h) (s:=s) (W:=W) (U:=U)):=by
 rintro ⟨q,j,a,b⟩ ⟨q',j',a',b'⟩ he
 obtain⟨hj,hi,ha,hb⟩:j.val=j'.val∧q.val-j.val=q'.val-j'.val ∧
   a.val=a'.val∧moo b=moo b':=by simpa[mp9] using he
 have hqj:=(Nat.le_of_lt_succ j.isLt).trans (min_le_left _ _)
 have hq'j':=(Nat.le_of_lt_succ j'.isLt).trans (min_le_left _ _)
 have hq:q=q':=Fin.ext (by omega)
 subst q'
 have hje:j=j':=Fin.ext hj
 subst j'
 have hae:a=a':=Fin.ext ha
 subst a'
 have hbe:=mos U hb
 subst b'
 rfl
private theorem mqa{h:ℕ}{s:Shape}{W j i a:ℕ}
  {U:Fin 2→ℕ}{e:Fin 2 →₀ ℕ}(hE:l75 h s W j i a e)
  (hU:∀z,e z≤U z):∃k:mof h s W U,mp9 k=(j,i,a,e):=by
 obtain⟨hq,hj,_,ha⟩:=hE
 obtain⟨b,hb⟩:=moR e hU
 let q:Fin (s.B+1):=⟨i+j,by omega⟩
 let v:Fin (min q.val s.J+1):=⟨j,Nat.lt_succ_of_le (le_min (by dsimp[q];omega) hj)⟩
 let x:Fin (l76 h s W q.val v.val):=⟨a,(l5A h s W _ _ _).mpr ha⟩
 exact⟨⟨q,v,x,b⟩,by simp[mp9,q,v,x,hb]⟩
private def mqj{h:ℕ}{s:Shape}{W:ℕ}{U:Fin 2→ℕ}
  (hbox:U 0+U 1≤ s.U)(k:mof h s W U):mpQ h s W U:=by
 refine⟨l5P (mp9 k), ?_, ?_⟩
 · intro j i a e he
   rw[l3F (mp9 k) (j,i,a,e),ite_eq_right]
   intro hEq
   apply he
   change l75 h s W (j,i,a,e).1 (j,i,a,e).2.1 (j,i,a,e).2.2.1 (j,i,a,e).2.2.2
   rw[←hEq]
   rcases k with ⟨q,v,x,b⟩
   have hq:=q.isLt
   have hv:=v.isLt
   have hvq:=min_le_left q.val s.J
   have hvJ:=min_le_right q.val s.J
   have hvq':q.val-v.val+v.val=q.val:=by omega
   have hboxv:=Nat.add_le_add (Nat.le_of_lt_succ (b 0).isLt) (Nat.le_of_lt_succ (b 1).isLt)
   simp only[mp9,l75,hvq',l69,moq]
   exact⟨by omega,by omega,hboxv.trans hbox,(l5A h s W _ _ _).mp x.isLt⟩
 · intro j i a e hz z
   change l3E _ j i a e≠0 at hz
   rw[l3F (mp9 k) (j,i,a,e)] at hz
   split_ifs at hz with he
   · change (j,i,a,e).2.2.2 z≤U z
     rw[←he]
     exact Nat.le_of_lt_succ (k.2.2.2 z).isLt
   · exact(hz rfl).elim
private def mp3(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  mpQ h s W U →ₗ[L] (mof h s W U→ L) where
 toFun P k:=l3E P (mp9 k).1 (mp9 k).2.1
  (mp9 k).2.2.1 (mp9 k).2.2.2
 map_add' P Q:=by funext k;simp[l3E]
 map_smul' c P:=by funext k;simp[l3E,Polynomial.coeff_smul]
private def mp2(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)
  (hbox:U 0+U 1≤ s.U):mpQ h s W U ≃ₗ[L] (mof h s W U→ L):=by
 classical
 refine LinearEquiv.ofBijective (mp3 h s W U) ⟨?_, ?_⟩
 · intro P Q hPQ
   apply Subtype.ext
   apply Polynomial.ext
   intro j
   apply Polynomial.ext
   intro i
   apply Polynomial.ext
   intro a
   apply MvPolynomial.ext
   intro e
   change l3E P j i a e=l3E Q j i a e
   by_cases he:l75 h s W j i a e
   · by_cases hb:∀z,e z≤U z
     · obtain⟨k,hk⟩:=mqa he hb
       have hval:=congrFun hPQ k
       change l3E P (mp9 k).1 (mp9 k).2.1 (mp9 k).2.2.1
        (mp9 k).2.2.2=l3E Q (mp9 k).1 (mp9 k).2.1
         (mp9 k).2.2.1 (mp9 k).2.2.2 at hval
       simpa only[hk] using hval
     · have hzero (R:mpQ h s W U):l3E R j i a e=0:=by
        by_contra hne
        exact hb (R.property.2 j i a e hne)
       rw[hzero P,hzero Q]
   · exact(P.property.1 j i a e he).trans (Q.property.1 j i a e he).symm
 · intro f
   refine⟨∑k,f k•mqj hbox k, ?_⟩
   funext d
   have hmono (k:mof h s W U):mp3 h s W U (mqj hbox k) d =
     if k=d then 1 else 0:=by
    change l3E (l5P (mp9 k)) (mp9 d).1 (mp9 d).2.1
     (mp9 d).2.2.1 (mp9 d).2.2.2=_
    simp only[l3F,(mqb h s W U).eq_iff]
   rw[map_sum]
   simp[Finset.sum_apply,hmono,mul_ite]
theorem mpR(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)
  (hbox:U 0+U 1≤ s.U):
  Module.finrank L (mpQ h s W U)=area U*lGd s (l76 h s W):=by
 rw[(mp2 h s W U hbox).finrank_eq,Module.finrank_pi]
 unfold mof lGd
 simp only[Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,mot,Finset.mul_sum]
 rw[←Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro q _
 rw[←Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro j _
 exact Nat.mul_comm _ _
end
end mnX
end Merged_KoalaRectSource
section Merged_KoalaRectCharge
namespace mnX
open a6C (Shape lGd)
def mqp(U d:Fin 2→ℕ)(r:ℕ):ℕ:=
 (U 0+1-r*d 0)*(U 1+1-r*d 1)
noncomputable def mqc(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ):ℕ:=
 lGd s fun q j=>
  let g:=(q-j)/E
  let x:=s.m*A+j-q*(131071-h)
  let c:=mqp U d
  (∑a∈Finset.range g,(c a-c (a+1))*(x-2*h*(j+a))) +
   c g*(x-2*h*(j+g))
def mp5(h nodes moment:ℕ)(U:Fin 2→ℕ):ℕ:=
 area U*nodes+h*(U 0+U 1+2)*moment
theorem mqr(U d:Fin 2→ℕ):mqp U d 0=area U:=by
 simp[mqp,area]
theorem mqq(U d:Fin 2→ℕ):Antitone (mqp U d):=
 fun _ _ h=>Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)
end mnX
end Merged_KoalaRectCharge
section Merged_KoalaRectPosition
namespace mnX
open Finset
open a6C (Shape lGd)
open mdp (mdr)
open scoped BigOperators
open mdp (miX aRo miN miU)
def mqm(A h:ℕ)(s:Shape)(W:ℕ):ℕ:=1+(s.m*A-1-W)/(2*h)
def mqi(U d:Fin 2→ℕ)(g r:ℕ):ℕ:=if r≤g then mqp U d r else 0
noncomputable def mpV(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)(W:ℕ):ℕ:=
 lGd s fun q j=>
  if q*(131071-h)≤W+j then mqi U d ((q-j)/E) (mqm A h s W-j) else 0
def mqf(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)(W j:ℕ):ℕ:=
 let r:=mqm A h s W-j
 (mdr (131071-h) s.B W j-r*E)*mqp U d r
private theorem mqg(k B W j r E:ℕ)(U d:Fin 2→ℕ)(hk:0<k)(he:0<E):
  (mdr k B W j-r*E)*mqp U d r =
   ∑q∈Ico j (B+1),if q*k≤W+j then mqi U d ((q-j)/E) r else 0:=by
 have hq (q:ℕ):q*k≤W+j↔q<(W+j)/k+1:=by
  rw[Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk]
 have hr (q:ℕ):r≤(q-j)/E↔r*E≤q-j:=Nat.le_div_iff_mul_le he
 have hI:(Ico j (B+1)).filter (fun q=>q*k≤W+j∧r≤(q-j)/E) =
   Ico (j+r*E) (min (B+1) ((W+j)/k+1)):=by
  ext q
  simp only[mem_filter,mem_Ico,hq,hr,lt_min_iff]
  omega
 simp_rw [mqi, ←ite_and]
 rw[←sum_filter,hI,sum_const,Nat.nsmul_eq_mul,Nat.card_Ico,mdr,Nat.sub_sub]
theorem mpW(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)(W:ℕ)
  (hk:0<131071-h)(he:0<E):
  (∑j∈range (s.J+1),mqf A h s E U d W j)=mpV A h s E U d W:=by
 rw[mpV, ←miU]
 exact sum_congr rfl fun j _=>mqg _ _ _ _ _ _ _ _ hk he
private theorem mql(top step t j g:ℕ)(U d:Fin 2→ℕ)
  (hj:j≤t)(hs:0<step):
  (∑W∈range top,if t≤W+j then mqi U d g (1+(top-1-W)/step-j) else 0) +
  ((∑a∈range g,(mqp U d a-mqp U d (a+1))*(top+j-t-step*(j+a))) +
   mqp U d g*(top+j-t-step*(j+g))) =
  area U*(top+j-t):=by
 let C:=mqi U d g
 let L W:=1+(top-1-W)/step-j
 have hmono:Antitone C:=by
  intro a b hab
  by_cases hb:b≤g
  · simpa only[C,mqi,ite_eq_left hb,ite_eq_left (hab.trans hb)] using
     mqq U d hab
  · simp[C,mqi,hb]
 have hmin (l:ℕ):C (min (g+1) l)=C l:=by
  by_cases hl:l≤g+1
  · rw[min_eq_right hl]
  · rw[min_eq_left (by omega)]
    simp[C,mqi,show ¬ g+1≤g by omega,show ¬ l≤g by omega]
 have hsplit:
   (∑a∈range (g+1),(C a-C (a+1))*(top+j-t-step*(j+a))) =
    (∑a∈range g,(mqp U d a-mqp U d (a+1))*(top+j-t-step*(j+a))) +
    mqp U d g*(top+j-t-step*(j+g)):=by
  rw[sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro a ha
    simp[C,mqi,(mem_range.mp ha).le,Nat.succ_le_of_lt (mem_range.mp ha)]
  · simp[C,mqi,show ¬ g+1≤g by omega]
 rw[←hsplit]
 change (∑W∈range top,if t≤W+j then C (L W) else 0)+_=_
 have hzero:C 0=area U:=by simp[C,mqi,mqr]
 rw[←hzero]
 simp_rw [←aRo top j t _ _ hj]
 rw[sum_comm (s:=range (g+1)), ←sum_add_distrib]
 have hbase:=aRo top j t 0 (C 0) hj
 rw[Nat.sub_zero] at hbase
 rw[←hbase]
 apply sum_congr rfl
 intro W hW
 have hWt:=mem_range.mp hW
 by_cases h:t≤W+j
 · simp only[h,true_and,Nat.add_zero,hWt,ite_true]
   have hsum:=miX C hmono (g+1) (L W)
   rw[hmin,add_comm] at hsum
   rw[←hsum]
   congr 1
   apply sum_congr rfl
   intro a _
   simp only[show a<L W↔W+step*(j+a)<top from miN _ _ _ _ _ hWt hs]
 · simp[h]
theorem mpX(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)
  (hh:0<2*h)(hk:1≤131071-h):
  (∑W∈range (s.m*A),mpV A h s E U d W)+mqc A h s E U d =
   area U*lGd s (fun q j=>s.m*A+j-q*(131071-h)):=by
 have hswap (F:ℕ→ℕ→ℕ→ℕ):
   (∑W∈range (s.m*A),lGd s (F W)) =
    lGd s (fun q j=> ∑W∈range (s.m*A),F W q j):=by
  unfold lGd
  rw[sum_comm]
  apply sum_congr rfl
  intro q _
  rw[sum_comm]
 simp only[mpV,mqc]
 rw[hswap]
 simp only[lGd, ←sum_add_distrib,mul_sum]
 apply sum_congr rfl
 intro q _
 apply sum_congr rfl
 intro j hj
 have hjq:j≤q:=(Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
 have hq:q≤q*(131071-h):=by simpa using Nat.mul_le_mul_left q hk
 exact mql (s.m*A) (2*h) (q*(131071-h)) j ((q-j)/E) U d (hjq.trans hq) hh
end mnX
end Merged_KoalaRectPosition
end Merged_KoalaRectPosition
section Merged_KoalaRectCutoff
section Merged_KoalaRectQuotient
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace mnX
noncomputable section
open Polynomial MvPolynomial
open a6C (FX Equation)
open Cardinal
open mdp (mgN mgO flatten)
def moj(f:Equation)(z:Fin 2):ℕ:=(mgN f).degreeOf z
theorem mok(f:Equation)(z:Fin 2)(u:ℕ):
  moj f z≤u↔ ∀i:ℕ,(f.coeff i).degreeOf z≤u:=by
 unfold moj
 constructor
 · intro h i
   apply MvPolynomial.degreeOf_le_iff.mpr
   intro d hd
   have hs:d∈(mgN f).support:=by
    rw[MvPolynomial.mem_support_iff] at hd ⊢
    intro hz
    apply hd
    rw[←mgO,hz,Polynomial.coeff_zero]
   exact(MvPolynomial.degreeOf_le_iff.mp h) d hs
 · intro h
   apply MvPolynomial.degreeOf_le_iff.mpr
   intro d hd
   obtain⟨i,hi⟩:=Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
   apply(MvPolynomial.degreeOf_le_iff.mp (h i)) d
   rwa[MvPolynomial.mem_support_iff, ←mgO, ←Polynomial.mem_support_iff]
theorem mol{f g:Equation}(hf:f≠0)(hg:g≠0)(z:Fin 2):
  moj (f*g) z=moj f z+moj g z:=by
 unfold moj
 rw[map_mul,MvPolynomial.degreeOf_mul_eq (by simpa using hf) (by simpa using hg)]
theorem mom{f:Equation}(hf:f≠0)(n:ℕ)(z:Fin 2):
  moj (f^n) z=n*moj f z:=by
 induction n with
 | zero=>simp[moj]
 | succ n ih=>rw[pow_succ,mol (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
private abbrev moc(a:ℕ)(u:Fin 2→ℕ):=Fin a×(∀z:Fin 2,Fin (u z))
private def mpH{a:ℕ}{u:Fin 2→ℕ}(k:moc a u):
  Option (Fin 2) →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun z=>z.elim k.1.val (fun i=>(k.2 i).val))
private def mpI(a:ℕ)(u:Fin 2→ℕ):Finset (Option (Fin 2) →₀ ℕ):=
 Finset.univ.image (mpH (a:=a) (u:=u))
private theorem moW{q:Equation}{a:ℕ}{u:Fin 2→ℕ}
  (hy:q.natDegree<a)(hu:∀z,moj q z<u z):
  flatten q∈restrictSupport FX (↑(mpI a u):Set (Option (Fin 2) →₀ ℕ)):=by
 apply(MvPolynomial.mem_restrictSupport_iff FX).mpr
 intro m hm
 have hc:((mgN q).coeff m.some).coeff (m none)≠0:=by
  change ((optionEquivRight FX (Fin 2) (flatten q)).coeff m.some).coeff (m none)≠0
  rw[optionEquivRight_coeff_coeff,Finsupp.optionElim_some]
  exact MvPolynomial.mem_support_iff.mp hm
 have hs:m.some∈(mgN q).support:=
  MvPolynomial.mem_support_iff.mpr (fun hz=>hc (by rw[hz,Polynomial.coeff_zero]))
 have hq:(q.coeff (m none)).coeff m.some≠0:=by rwa[←mgO]
 have hmY:m none<a:=(Polynomial.le_natDegree_of_ne_zero (fun hz=>hq (by simp[hz]))).trans_lt hy
 have hmU (z:Fin 2):m (some z)<u z:=
  (MvPolynomial.le_degreeOf_of_mem_support z hs).trans_lt (hu z)
 let k:moc a u:=⟨⟨m none,hmY⟩,fun z=>⟨m (some z),hmU z⟩⟩
 change m∈mpI a u
 refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _, ?_⟩
 ext z
 cases z<;>simp[mpH,k]
theorem mpP(C:Submodule FX Equation){g:Equation}(hg:g≠0)
  {a yspent:ℕ}{U bg4:Fin 2→ℕ}(hyspent:yspent≤g.natDegree)
  (hspent:∀z,bg4 z≤ moj g z)
  (hC:∀c∈C,c≠0→c.natDegree<a ∧
   (∀i z,(c.coeff i).degreeOf z≤U z)∧g∣c):
  Module.rank FX C≤(↑((a-yspent)*(U 0+1-bg4 0)*(U 1+1-bg4 1)):Cardinal):=by
 classical
 let u (z:Fin 2):=U z+1-bg4 z
 let S:=mpI (a-yspent) u
 let B:=restrictSupport FX (↑S:Set (Option (Fin 2) →₀ ℕ))
 let _:Module.Finite FX B:=restrictSupport_finite S.finite_toSet
 let m:B →ₗ[FX] Equation:=
  (LinearMap.mulLeft FX g).comp (flatten.symm.toLinearMap.comp B.subtype)
 have hm:C≤LinearMap.range m:=by
  intro c hc
  by_cases hn:c=0
  · rw[hn]
    exact(LinearMap.range m).zero_mem
  · obtain⟨hY,hU,q,rfl⟩:=hC c hc hn
    have hq:q≠0:=right_ne_zero_of_mul hn
    have hqY:q.natDegree<a-yspent:=by
     rw[Polynomial.natDegree_mul hg hq] at hY
     omega
    have hqU (z:Fin 2):moj q z<u z:=by
     have hu:=(mok (g*q) z (U z)).mpr (fun i=>hU i z)
     rw[mol hg hq] at hu
     have hs:=hspent z
     dsimp[u]
     omega
    refine⟨⟨flatten q,moW hqY hqU⟩, ?_⟩
    change g*flatten.symm (flatten q)=g*q
    rw[AlgEquiv.symm_apply_apply]
 have hB:Module.finrank FX B≤(a-yspent)*(U 0+1-bg4 0)*(U 1+1-bg4 1):=by
  rw[MvPolynomial.finrank_restrictSupport_finset]
  calc
   S.card≤Fintype.card (moc (a-yspent) u):=by
    simpa only[S,mpI,Finset.card_univ] using
     (Finset.card_image_le (s:=(Finset.univ:Finset (moc (a-yspent) u)))
      (f:=mpH))
   _=_:=by
    simp only[moc,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,Fin.prod_univ_two,u]
    rw[Nat.mul_assoc]
 calc
  _≤Module.rank FX (LinearMap.range m):=Submodule.rank_mono hm
  _≤Module.rank FX B:=rank_range_le m
  _≤_:=by rw[←Module.finrank_eq_rank];exact_mod_cast hB
end
end mnX
end Merged_KoalaRectQuotient
section Merged_KoalaRectCutoff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace mnX
noncomputable section
open Finset Polynomial
open a6C (FX Jet Equation Shape)
open lER (lE5)
open mdp (mdr)
open mdp (mf3 mgm mfV)
open scoped BigOperators
theorem mp0(step B J k E W:ℕ)(U d:Fin 2→ℕ)
  (V:Submodule FX Jet){f:Equation}(hf:f≠0)(hE:E≤f.natDegree)
  (hk:0<step)
  (hrow:∀{P:Jet},P∈V→ P≠0 →
   P.leadingCoeff.natDegree+P.natDegree≤B∧P.natDegree≤J)
  (haxis:∀P∈V, ∀j i z,((P.coeff j).coeff i).degreeOf z≤U z)
  (hlead:∀P∈V,P≠0 →
   (P.leadingCoeff.natDegree+P.natDegree)*step≤W+P.natDegree)
  (hdvd:∀P∈V,P≠0→f^(k-P.natDegree)∣P.leadingCoeff)
  (hslots:∀r,mqp U (moj f) r≤ mqp U d r):
  Module.finrank FX V≤ ∑j∈range (J+1),
   (mdr step B W j-(k-j)*E)*mqp U d (k-j):=by
 refine mfV (F:=FX) (A:=Equation) V (fun j=>(mdr step B W j-(k-j)*E)*mqp U d (k-j))
  (J+1) ?_ ?_
 · intro j
   let r:=k-j
   have hmul:=mpP (mf3 (F:=FX) (A:=Equation) V j).range
    (g:=f^r) (pow_ne_zero r hf)
    (a:=mdr step B W j) (yspent:=r*E)
    (U:=U) (bg4:=fun z=>r*moj f z)
    (by rw[Polynomial.natDegree_pow];exact Nat.mul_le_mul_left _ hE)
    (fun z=>by rw[mom hf]) ?_
   · apply hmul.trans
     rw[Nat.mul_assoc]
     change (↑((mdr step B W j-r*E)*mqp U (moj f) r):Cardinal) ≤
      ↑((mdr step B W j-r*E)*mqp U d r)
     exact_mod_cast Nat.mul_le_mul_left (mdr step B W j-r*E) (hslots r)
   · rintro c ⟨⟨P,hP⟩,rfl⟩ hc
     change P.coeff j≠0 at hc
     obtain⟨hpV,hd⟩:=mgm.mp hP
     have hn:P≠0:=by
      intro hz
      exact hc (by simp[hz])
     have hj:P.natDegree=j:=
      le_antisymm (Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hn).2 hd))
       (le_natDegree_of_ne_zero hc)
     obtain⟨hB,_⟩:=hrow hpV hn
     have amP:=hlead P hpV hn
     have hdiv:=hdvd P hpV hn
     rw[hj] at hB amP hdiv
     change (P.coeff j).natDegree<_∧(∀i z,((P.coeff j).coeff i).degreeOf z≤U z) ∧
      f^r∣P.coeff j
     refine⟨?_,haxis P hpV j, ?_⟩
     · rw[←hj,coeff_natDegree,hj]
       have hle:=(Nat.le_div_iff_mul_le hk).2 amP
       unfold mdr
       omega
     · rwa[←hj,coeff_natDegree]
 · intro P hp
   by_cases hn:P=0
   · simp[hn]
   · exact(natDegree_lt_iff_degree_lt hn).1 (Nat.lt_succ_of_le (hrow hp hn).2)
theorem mp4(A h:ℕ)(s:Shape)(E W:ℕ)(U d:Fin 2→ℕ)
  (V:Submodule FX Jet){f:Equation}(hf:f≠0)(hE:E≤f.natDegree)
  (hk:0<131071-h)(he:0<E)
  (hsupport:∀P∈V,lE5 P s)
  (haxis:∀P∈V, ∀j i z,((P.coeff j).coeff i).degreeOf z≤U z)
  (hlead:∀P∈V,P≠0 →
   (P.leadingCoeff.natDegree+P.natDegree)*(131071-h)≤W+P.natDegree)
  (hdvd:∀P∈V,P≠0→f^(mqm A h s W-P.natDegree)∣P.leadingCoeff)
  (hslots:∀r,mqp U (moj f) r≤ mqp U d r):
  Module.finrank FX V≤ mpV A h s E U d W:=by
 have hrow {P:Jet} (hP:P∈V) (hn:P≠0):
   P.leadingCoeff.natDegree+P.natDegree≤ s.B∧P.natDegree≤ s.J:=by
  have hn':(P.coeff P.natDegree).coeff P.leadingCoeff.natDegree≠0:=by
   rw[coeff_natDegree,coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  exact⟨(hsupport P hP _ _ hn').1,(hsupport P hP _ _ hn').2.1⟩
 rw[←mpW _ _ _ _ _ _ _ hk he]
 exact mp0 _ _ _ _ _ _ U d V hf hE hk hrow haxis hlead hdvd hslots
end
end mnX
end Merged_KoalaRectCutoff
end Merged_KoalaRectCutoff
end Merged_KoalaRectCutoff
section Merged_KoalaRectRank
section Merged_KoalaRectPhysical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option autoImplicit false
namespace mnX
noncomputable section
open Polynomial a6C dZW l2G
open K1 (I)
open scoped BigOperators
open l2G (Low cut l5v l44 l5W l5X l3I l5Q l7o l5N l6h l7e l6T sx sy sv l6c l6d l6b l59)
private abbrev moe(s:Shape)(U:Fin 2→ℕ):=
 (Σ q:Fin (s.B+1),Σ k:Fin (min q.val s.J+1),
  Fin (s.m+min q.val s.J-(q.val+2*k.val)))×mnR U
private theorem mqd(s:Shape)(U:Fin 2→ℕ):
  Fintype.card (moe s U)=lGd s (fun q k=>s.m+min q s.J-(q+2*k))*area U:=by
 unfold moe
 rw[Fintype.card_prod,mot,lGd]
 congr 1
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range
  (fun q:ℕ=> ∑k:Fin (min q s.J+1),(s.m+min q s.J-(q+2*k.val)))]
 refine Finset.sum_congr rfl (fun q _=> ?_)
 exact Fin.sum_univ_eq_sum_range (fun k=>s.m+min q s.J-(q+2*k)) (min q s.J+1)
private def mqe(s:Shape)(U:Fin 2→ℕ)(i:moe s U):Low s.m→ L:=
 cut s (l5v i.1.1.val (min i.1.1.val s.J) i.1.2.1.val i.1.2.2.val (moo i.2))
private def mqs(s:Shape)(U:Fin 2→ℕ):Submodule L (Low s.m→ L):=
 Submodule.span L (Set.range (mqe s U))
private abbrev mqn(s:Shape)(U:Fin 2→ℕ):Submodule L Source:=
 (mqs s U).comap (cut s)
private theorem mqv(s:Shape)(U:Fin 2→ℕ)(q k a:ℕ)(e:Fin 2 →₀ ℕ)
  (hq:q≤ s.B)(hk:k≤ min q s.J)(he:∀z,e z≤U z):
  l5v q (min q s.J) k a e∈mqn s U:=by
 change cut s _∈mqs s U
 have hd:min q s.J≤q:=min_le_left _ _
 by_cases ha:a<s.m+min q s.J-(q+2*k)
 · obtain⟨i,rfl⟩:=moR e he
   exact Submodule.subset_span
    ⟨(⟨⟨q,Nat.lt_succ_of_le hq⟩,⟨⟨k,Nat.lt_succ_of_le hk⟩,⟨a,ha⟩⟩⟩,i),rfl⟩
 · rw[LinearMap.mem_ker.mp (l44 s q (min q s.J) k a e (by omega))]
   exact(mqs s U).zero_mem
private theorem mqB(s:Shape)(U:Fin 2→ℕ)(a b j:ℕ)(e:Fin 2 →₀ ℕ)
  (hq:b+j≤ s.B)(hj:j≤ s.J)(he:∀z,e z≤U z):
  l2G.l6T (MvPolynomial.monomial e 1)*l2G.sx^a*l7o^b*l2G.sv^j∈mqn s U:=by
 let q:=b+j
 let d:=min q s.J
 have hd:d≤q:=min_le_left _ _
 have hjd:j≤d:=le_min (Nat.le_add_left _ _) hj
 let p:=l2G.l6T (MvPolynomial.monomial e 1)*l2G.sx^a*l2G.sv^j*l7o^(q-d)
 have hpow:l7o^b=l7o^(q-d)*l7o^(d-j):=by
  rw[←pow_add,show q-d+(d-j)=b by dsimp only[q] at *;omega]
 have hexpand:p*(l2G.sy+l2G.sx*l2G.sv)^(d-j)∈mqn s U:=by
  apply l5W
  intro k hk
  have hV:d-k=j+(d-j-k):=by omega
  have hgen:=mqv s U q k (a+(d-j-k)) e hq (by omega) he
  change l5v q d k (a+(d-j-k)) e∈_ at hgen
  rw[l5v,hV] at hgen
  dsimp only[p]
  rw[l3I]
  exact hgen
 dsimp only[p] at hexpand
 change (l2G.l6T (MvPolynomial.monomial e 1)*l2G.sx^a*l2G.sv^j*l7o^(q-d)) *
  l7o^(d-j)∈mqn s U at hexpand
 rw[l5Q (l2G.l6T (MvPolynomial.monomial e 1)*l2G.sx^a),mul_assoc
  (l2G.l6T (MvPolynomial.monomial e 1)*l2G.sx^a), ←hpow] at hexpand
 exact hexpand
private theorem mqP(s:Shape)(U:Fin 2→ℕ)(x r:L)(a b j:ℕ)
  (e:Fin 2 →₀ ℕ)(hq:b+j≤ s.B)(hj:j≤ s.J)(he:∀z,e z≤U z):
  l2G.l6T (MvPolynomial.monomial e 1)*(l2G.sx+algebraMap L Source x)^a *
   (l7o+algebraMap L Source r)^b*l2G.sv^j∈mqn s U:=by
 let p:=l2G.l6T (MvPolynomial.monomial e 1)*l2G.sv^j
 have h:(p*(l7o+algebraMap L Source r)^b) *
   (l2G.sx+algebraMap L Source x)^a∈mqn s U:=by
  apply l5X
  intro t _
  have h':(p*l2G.sx^t)*(l7o+algebraMap L Source r)^b∈mqn s U:=by
   apply l5X
   intro k hk
   dsimp only[p]
   rw[l5Q]
   exact mqB s U t k j e (by omega) hj he
  rw[mul_right_comm]
  exact h'
 rw[mul_right_comm p] at h
 dsimp only[p] at h
 rw[l5Q] at h
 exact h
private theorem moi(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)(x r:L)
  (P:mpQ h s W U):cut s (l25 x r P.val)∈mqs s U:=by
 change P.val∈(mqn s U).comap (l25 x r).toLinearMap
 apply l5N
 intro j b a e hne
 have hel:l75 h s W j b a e:=by
  by_contra hn
  exact hne (P.property.1 j b a e hn)
 obtain⟨hq,hj,_,_⟩:=hel
 have he:=P.property.2 j b a e hne
 change l25 x r _∈mqn s U
 rw[←l6h,l7e,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_smul]
 apply(mqn s U).smul_mem
 simp only[map_mul,map_pow,l2G.l6c,l2G.l6d,l2G.l6b,l2G.l59]
 exact mqP s U x r a b j e hq hj he
theorem mqk(h:ℕ)(word:I→ L)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Module.finrank L (mpQ h s W U) ≤
   area U*mn1.mnE s+Module.finrank L (mp1 h word s W U):=by
 classical
 by_cases hzero:Module.finrank L (mpQ h s W U)=0
 · simp[hzero]
 let _:Module.Finite L (mpQ h s W U):=
  Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
 let _:Module.Finite L (mqs s U):=Module.Finite.span_of_finite L (Set.finite_range _)
 let f:mpQ h s W U →ₗ[L] (I→mqs s U):=
  LinearMap.pi fun i=>LinearMap.codRestrict (mqs s U)
   (((cut s).comp (l25 (d0b i) (word i)).toLinearMap).domRestrict (mpQ h s W U))
   (moi h s W U (d0b i) (word i))
 let g:LinearMap.ker f →ₗ[L] mp1 h word s W U:=
  LinearMap.codRestrict _ ((mpQ h s W U).subtype.comp (LinearMap.ker f).subtype) (by
   intro P
   refine⟨⟨P.val.property.1, ?_⟩,P.val.property.2⟩
   intro i a b j e hab
   have hz:=LinearMap.mem_ker.mp P.property
   exact congrArg (fun t:I→mqs s U=>(t i).val (Low.mk j b a e hab)) hz)
 have hg:Function.Injective g:=by
  intro P Q hPQ
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun R:mp1 h word s W U=>R.val) hPQ
 have hle:mp1 h word s W U≤ mpQ h s W U:=
  fun _ hP=>⟨hP.1.1,hP.2⟩
 let _:Module.Finite L (mp1 h word s W U):=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 have hk:=LinearMap.finrank_le_finrank_of_injective hg
 have hn:=f.finrank_range_add_finrank_ker
 have hspan:Module.finrank L (mqs s U)≤Fintype.card (moe s U):=
  finrank_range_le_card (R:=L) (mqe s U)
 have htarget:Module.finrank L (I→mqs s U)≤area U*mn1.mnE s:=by
  rw[Module.finrank_pi_fintype]
  apply(Finset.sum_le_sum (fun (_:I) _=>hspan)).trans_eq
  rw[mqd,Finset.sum_const,Finset.card_univ,ProximityPrize.Benchmark.IRSProfile.card_index,
   smul_eq_mul,mn1.mnE]
  ac_rfl
 have hr:=(LinearMap.range f).finrank_le.trans htarget
 omega
end
end mnX
end Merged_KoalaRectPhysical
section Merged_KoalaRectRank
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace mnX
noncomputable section
open a6C dZW l2M
open K1 (I)
open scoped BigOperators Polynomial
open l2M (Position l3a l7s l29 l7t lTg l3W l48 l7J l3K)
open l2F (l76 l77)
open mn1 (mqU)
private def mqh{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):mpY Crt word s W U →ₗ[L] complete Crt word s W:=
 Submodule.inclusion inf_le_left
private instance mpZ {h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):Module.Finite L (mpY Crt word s W U):=by
 let _:Module.Finite L (complete Crt word s W):=l3K Crt word s W
 exact Module.Finite.of_injective (mqh Crt word s W U)
  (Submodule.inclusion_injective inf_le_left)
private def mpT{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):mpY Crt word s W U →ₗ[L] (Position→ L):=
 (l3a Crt word s W).comp (mqh Crt word s W U)
private theorem mpU{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Module.finrank L (mpT Crt word s W U).range ≤
   Module.finrank FX (mp6 Crt word s W U):=by
 classical
 let R:=mp6 Crt word s W U
 have:Module.Finite FX R:=by
  change Module.Finite FX (Submodule.span FX ((mpY Crt word s W U).map l3t.toLinearMap:Set Jet))
  exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance).span (A:=FX))
 let F:=mpT Crt word s W U
 let b:=Module.finBasis L F.range
 have hex (k:Fin (Module.finrank L F.range)):
   ∃P:mpY Crt word s W U,F P=(b k:Position→ L):=(b k).property
 choose P hP using hex
 have hli:LinearIndependent L (fun k t=>
   (l7s (P k:Source) t).coeff (l29 h s W t)):=by
  change LinearIndependent L (F ∘ P)
  have heq:F ∘ P=fun k=>((b k:F.range):Position→ L):=funext hP
  rw[heq]
  exact b.linearIndependent.map' F.range.subtype F.range.ker_subtype
 have heval:LinearIndependent FX (fun k=>l3t (P k:Source)):=by
  apply LinearIndependent.of_comp lTg
  have hf:lTg ∘ (fun k=>l3t (P k:Source)) =
    fun k t=>algebraMap (Polynomial L) FX (l7s (P k:Source) t):=
   funext fun k=>funext fun t=>l3W (P k:Source) t
  rw[hf]
  exact l48 (fun k=>l7s (P k:Source))
   (l29 h s W) (fun k=>l7t (mqh Crt word s W U (P k))) hli
 let u (k:Fin (Module.finrank L F.range)):R:=
  ⟨l3t (P k:Source),Submodule.subset_span ⟨_,(P k).property,rfl⟩⟩
 have hu:LinearIndependent FX u:=LinearIndependent.of_comp R.subtype heval
 simpa[F,R] using hu.fintype_card_le_finrank
private theorem mqt{h:ℕ}{D:dZ0 h}{Crt:dZR D}{word:I→ L}
  {s:Shape}{W:ℕ}{U:Fin 2→ℕ}(P:(mpT Crt word s W U).ker)
  {j i a:ℕ}{e:Fin 2 →₀ ℕ}(hn:l3E (P.1:Source) j i a e≠0):
  a+(i+j)*(131071+h)<W+(s.B+s.J)*(2*h)+j:=by
 let q:(l3a Crt word s W).ker:=
  ⟨mqh Crt word s W U P.1,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp P.property)⟩
 exact l7J q hn
theorem mqu{h:ℕ}(hraw:h≤131070){D:dZ0 h}
  (Crt:dZR D)(word:I→ L)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Module.finrank L (mpY Crt word s W U) ≤
   ∑t∈Finset.range (W+1),Module.finrank FX (mp6 Crt word s t U):=by
 induction W with
 | zero=>
  let F:=mpT Crt word s 0 U
  have hker:F.ker= ⊥ := by
   apply bot_unique
   intro P hP
   rw[Submodule.mem_bot]
   apply Subtype.ext
   apply mqU hraw Crt s (P:Source) P.property.1.2
   intro j i a e hn
   simpa only[zero_add] using mqt (⟨P,hP⟩:F.ker) hn
  have hr:=F.finrank_range_add_finrank_ker
  rw[hker,finrank_bot,add_zero] at hr
  simpa[←hr,F] using mpU Crt word s 0 U
 | succ W ih=>
  rw[Finset.sum_range_succ]
  let F:=mpT Crt word s (W+1) U
  have hmem (P:F.ker):(P.1:Source)∈mpY Crt word s W U:=by
   refine⟨⟨⟨?_,P.1.property.1.1.2⟩,P.1.property.1.2⟩,P.1.property.2⟩
   intro j i a e hb
   by_contra hn
   have he:l75 h s (W+1) j i a e:=by
    by_contra hh
    exact hn (P.1.property.1.1.1 j i a e hh)
   have hl:=mqt P hn
   exact hb ⟨he.1,he.2.1,he.2.2.1,by omega⟩
  let f:=((mpY Crt word s (W+1) U).subtype.comp F.ker.subtype).codRestrict _ hmem
  have hfound:Function.Injective f:=by
   intro P Q he
   apply Subtype.ext
   apply Subtype.ext
   exact congrArg (fun x:mpY Crt word s W U=>(x:Source)) he
  have hker:=LinearMap.finrank_le_finrank_of_injective hfound
  have hr:=F.finrank_range_add_finrank_ker
  have ha:=mpU Crt word s (W+1) U
  change Module.finrank L F.range≤_ at ha
  omega
theorem mpS(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)
  (hraw:h≤131071)(hbox:U 0+U 1≤ s.U)(hw:l6z h s W):
  Module.finrank L (mpQ h s W U) =
   area U*lGd s (fun q j=>W+1+j-q*(131071-h)) +
    2*h*area U*mn1.mpz s:=by
 rw[mpR _ _ _ _ hbox]
 have hsum:lGd s (l76 h s W) =
   lGd s (fun q j=>W+1+j-q*(131071-h))+2*h*mn1.mpz s:=by
  unfold mn1.mpz lGd
  simp only[Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro j hj
  exact l77 hraw hw (by simpa using hq) (by simpa using hj)
 rw[hsum]
 ring
end
end mnX
end Merged_KoalaRectRank
end Merged_KoalaRectRank
section Merged_FrontCore82258Model
section Merged_HighCore82258Data
set_option autoImplicit true
set_option maxRecDepth 18000
namespace mnV
abbrev mnj:=mnl.mnj
abbrev aCN:=mnl.aCN
open a6C (Shape lGd triangle slots)
end mnV
end Merged_HighCore82258Data
end Merged_FrontCore82258Model
section Merged_HighCore82258Source
section Merged_GoldBranch7N1
set_option autoImplicit true
section
namespace mn9
open mnl (mnj)
open mn1 (mnE mo3)
open mn5 (mqF mqE)
open mn6 (mpc mo4)
structure mnS(t:mnj):Prop where
 nodes:mnE t.shape=t.mnE
 moment:mo3 t.shape.B t.shape.J≤t.mnI∧t.shape.B<K1.p
theorem checked(t:mnj){m B J N M:ℕ}
  (hm:t.shape.m=m)(hB:t.shape.B=B)(hJ:t.shape.J=J)
  (hN:t.mnE=N)(hM:t.mnI=M)
  (hmJ:2*J≤ m)(hJB:m+J≤B+1)
  (hnode:262144*mqE (m-2*J) J=6*N)
  (hchar:B<K1.p)(hbound:mpc B J=M):mnS t:=by
 have h:=mqF t.shape (by rw[hm,hJ];exact hmJ) (by rw[hm,hJ,hB];exact hJB)
 rw[hm,hJ,hnode, ←hN] at h
 refine⟨by omega, ?_⟩
 rw[hB,hJ,hM]
 exact⟨(mo4 _ _).trans hbound.le,hchar⟩
end mn9
end
end Merged_GoldBranch7N1
end Merged_HighCore82258Source
end
section
section Merged_KoalaRectAxes
namespace mnY
open mnX (area mp5 mqc mqp)
open a6C (Shape)
def swap(u:Fin 2→ℕ):Fin 2→ℕ:= ![u 1,u 0]
@[simp] theorem swap_zero (u:Fin 2→ℕ):swap u 0=u 1:=rfl
@[simp] theorem swap_one (u:Fin 2→ℕ):swap u 1=u 0:=rfl
theorem mqH(u d:Fin 2→ℕ)(r:ℕ):
  mqp (swap u) (swap d) r=mqp u d r:=by
 simp only[mqp,swap_zero,swap_one]
 exact Nat.mul_comm _ _
theorem moM(h nodes moment:ℕ)(u:Fin 2→ℕ):
  mp5 h nodes moment (swap u)=mp5 h nodes moment u:=by
 simp only[mp5,area,swap_zero,swap_one]
 ring
theorem mo1(A h:ℕ)(s:Shape)(E:ℕ)(u d:Fin 2→ℕ):
  mqc A h s E (swap u) (swap d)=mqc A h s E u d:=by
 simp only[mqc,mqH]
end mnY
end Merged_KoalaRectAxes
end
