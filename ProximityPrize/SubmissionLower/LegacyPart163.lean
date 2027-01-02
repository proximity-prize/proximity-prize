-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart162
import Mathlib.Algebra.Order.Sub.Prod
set_option linter.all false

set_option Elab.async false

noncomputable section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960HelperSourceArithmetic
section Merged_UpperBranch8
set_option autoImplicit true
section
set_option autoImplicit false
namespace mrG
noncomputable section
open P1 (K I node)
open a6C (FX Equation Seeds atX lFz dLt)
open dJT (Dx)
open Polynomial (eval₂RingHom)
abbrev lI2:=Polynomial Equation
instance msF:CommRing lI2:= @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
open scoped BigOperators
end
end mrG
end
end Merged_UpperBranch8
section Merged_UpperBranch4
set_option autoImplicit true
section
namespace mrB
noncomputable section
open Polynomial
open P1 (K p)
open mnl (aCN)
open a6C (Shape Jet Seeds FX lEB atX gbv lF7 lFz)
open dHs (dJB ODE lEV)
open lEQ (Active ajh lEI lEU lFx mass lF2 weight dot)
open lNt (lNC lND lNy lNz)
open scoped BigOperators Classical
abbrev kBv:=Fin 4→ℚ
def msM(S:Finset (Ideal dJB)):kBv:=fun k=>mass S k
def msc(a c:kBv):ℚ:= ∑k,a k*c k
def ms3(s t:Shape):ℕ:=min s.U t.U
def ms2(s t:Shape):ℕ:=min s.B t.B
def mtl(s t:Shape)(x z r m:ℕ)(square:Bool)(k:Fin 4):ℚ:=
 let n:=m+1-r
 let d:=if square || (k == 3) then n^2 else n
 (lNy x z k:ℚ)/lNz r k +
  (lNC (lND s x z) (lND t x z) k:ℚ)/d
def mr4(s t:Shape)(r m:ℕ)(square:Bool)(k:Fin 4):ℚ:=
 let xs:=[0,ms3 s t]
 let zMax:=ms2 s t
 let zs:=[0,zMax,min zMax (s.B-s.J),min zMax (t.B-t.J)]
 (xs.flatMap fun x=>zs.map fun z=>mtl s t x z r m square k).foldl max 0
def ms4(s t:Shape)(aK5:ℕ)(square:Bool):kBv:=
 fun k=>
  let m:=aK5+1
  (List.range m).foldl
   (fun a r=>min a (mr4 s t (r+1) m square k))
   (mr4 s t 1 m square k)
def mrH:Prop:=
 ∀(s t:Shape) (r:ℕ) (square:Bool) (P Q:Jet),
  0<r→ r<p→s.B<p→t.B<p→s.U<p→t.U<p →
  s.J≤ s.B→t.J≤t.B→ P≠0→Q≠0 →
  lER.lE5 P s→lER.lE5 Q t→lER.lET P Q →
  ∀(A:lEI P s) (B:lEI Q t) (S:Finset (Ideal dJB)),
  (square=true→ ∀I∈S,lEQ.dual I) →
  (∀I∈S,Active I∧lNK.lNZ P Q I ∧
   ¬ lFx A.equation I∧ ¬ lFx B.equation I ∧
   lEQ.lFU I P (r+1)∧lEQ.lFU I Q (r+1)) →
  ∀k,msM S k≤ ms4 s t r square k
def msa(s:Shape):Fin 3→ℕ:= ![s.B,s.J,s.U]
def msD(s:Shape)(k:Fin 4):Fin 3→ℕ:=
 ![![s.J,s.B-s.J,0], ![0,s.U,s.J], ![s.U,0,s.B], ![0,0,s.U]] k
def msC(cap old:Fin 3→ℕ)(s:Shape)(k:Fin 4):ℕ:=
 ∑j,(max (old j) (msD s k j)-old j)*cap j
def aDf(s:aCN):Shape:=
 let a:=s.free.shape
 let b:=s.agu.shape
 let j:=max a.J b.J
 ⟨0,max (a.B-a.J) (b.B-b.J)+j,j,max a.U b.U⟩
def running(v:ℕ→kBv):ℕ→kBv
 | 0=>fun _=>0
 | i+1=>fun k=>max (running v i k) (v i k)
def mty(n:ℕ)(v:ℕ→kBv)(hist:ℕ→kBv):ℚ:=
 ∑i∈Finset.range n,msc (fun k=>running v (i+1) k-running v i k) (hist i)
structure mrA(B J:ℕ):Prop where
 mrQ:2≤B
 msH:0<J
 jb:J≤B
 small:B<p
end
end mrB
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 900000
namespace mrB
noncomputable section
open dHs (dJB)
open lEQ (mass)
open scoped BigOperators Classical
theorem msN{S T:Finset (Ideal dJB)}(h:S⊆T)(k:Fin 4):
  msM S k≤ msM T k:=by
 exact(Nat.cast_le (α:=ℚ)).mpr (lEQ.lFQ h k)
theorem msO(S:Finset (Ideal dJB))(k:Fin 4):0≤ msM S k:=
 Nat.cast_nonneg _
theorem msP{S T:Finset (Ideal dJB)}(h:T⊆S)(k:Fin 4):
  msM (S \ T) k+msM T k=msM S k:=by
 unfold msM
 exact_mod_cast (Finset.sum_sdiff h:
  mass (S \ T) k+mass T k=mass S k)
theorem msf{v c:kBv}(hv:∀k,0≤v k)(hc:∀k,0≤c k):
  0≤ msc v c:=
 Finset.sum_nonneg fun k _=>mul_nonneg (hv k) (hc k)
theorem msd{v c d:kBv}(hv:∀k,0≤v k)(h:∀k,c k≤d k):
  msc v c≤ msc v d:=
 Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (h k) (hv k)
theorem mse{v w c:kBv}(hc:∀k,0≤c k)(h:∀k,v k≤w k):
  msc v c≤ msc w c:=
 Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (h k) (hc k)
theorem msh(a h:ℚ)(v w x:kBv):
  a*msc v x+h*msc w x=msc (fun k=>a*v k+h*w k) x:=by
 simp only[msc,Finset.mul_sum, ←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 ring
private theorem mtg(v:ℕ→kBv)(i:ℕ)(k:Fin 4):
  0≤running v i k:=by
 induction i with
 | zero=>exact le_rfl
 | succ i ih=>exact ih.trans (le_max_left _ _)
private theorem msI(v:ℕ→kBv)(i:ℕ)(k:Fin 4):
  0≤running v (i+1) k-running v i k:=
 sub_nonneg.mpr (le_max_left _ _)
private theorem mth(v:ℕ→kBv)(i:ℕ)(c:kBv):
  msc (running v (i+1)) c=msc (running v i) c +
   msc (fun k=>running v (i+1) k-running v i k) c:=by
 unfold msc
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 ring
private theorem ms7(v:ℕ→kBv)(hist:ℕ→kBv)(i:ℕ)
  {S T U:Finset (Ideal dJB)}(hT:T⊆S)(hU:U⊆S \ T)
  (hcap:∀k,msM S k≤hist i k):
  msc (v i) (msM U)+msc (running v (i+1)) (msM T) ≤
   msc (running v i) (msM S) +
    msc (fun k=>running v (i+1) k-running v i k) (hist i):=by
 have hleft:msc (v i) (msM U)≤ msc (running v (i+1)) (msM (S \ T)):=
  (mse (msO U) (fun k=>le_max_right _ _)).trans
   (msd (mtg v (i+1)) (msN hU))
 have hsplit:
   msc (running v (i+1)) (msM (S \ T))+msc (running v (i+1)) (msM T) =
    msc (running v (i+1)) (msM S):=by
  unfold msc
  rw[←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _=>by rw[←mul_add,msP hT]
 calc
  _≤_:=add_le_add hleft le_rfl
  _=_:=hsplit
  _=_:=mth v i _
  _≤_:=add_le_add le_rfl (msd (msI v i) hcap)
theorem mrP(n:ℕ)(v hist:ℕ→kBv)
  (akE aJx:ℕ→Finset (Ideal dJB))
  (next:∀i<n,akE (i+1)⊆akE i)
  (fail:∀i<n,aJx i⊆akE i \ akE (i+1))
  (cap:∀i<n, ∀k,msM (akE i) k≤hist i k):
  (∑i∈Finset.range n,msc (v i) (msM (aJx i))) +
   msc (running v n) (msM (akE n))≤ mty n v hist:=by
 induction n with
 | zero=>simp[running,msc,mty]
 | succ n ih=>
  have old:=ih (fun i hi=>next i (by omega)) (fun i hi=>fail i (by omega))
   (fun i hi=>cap i (by omega))
  have step:=ms7 v hist n (next n (by omega)) (fail n (by omega)) (cap n (by omega))
  unfold mty at old ⊢
  rw[Finset.sum_range_succ,Finset.sum_range_succ]
  linarith
theorem mst(n:ℕ)(v:ℕ→kBv)(S:Finset (Ideal dJB)):
  0≤ msc (running v n) (msM S):=
 msf (mtg v n) (msO S)
theorem mrO(n:ℕ)(v hist:ℕ→kBv)
  (akE aJx:ℕ→Finset (Ideal dJB))
  (next:∀i<n,akE (i+1)⊆akE i)
  (fail:∀i<n,aJx i⊆akE i \ akE (i+1))
  (cap:∀i<n, ∀k,msM (akE i) k≤hist i k):
  (∑i∈Finset.range n,msc (v i) (msM (aJx i)))≤ mty n v hist:=by
 have h:=mrP n v hist akE aJx next fail cap
 exact(le_add_of_nonneg_right (msf (mtg v n) (msO _))).trans h
end
end mrB
end
section
set_option maxSynthPendingDepth 10
namespace mrB
noncomputable section
open Polynomial
open P1 (K p)
open mnl (aCN)
open a6C (Shape lEB Jet Equation gbv lF7 dLt)
open dHs (dJB lEV lFC toJet lFp CoordinateRing SeedField dJM dJN ODE)
open lEQ (Active dual lFU lEI lEU lFx lE5 lEF lF2 weight dot lFL lFM lGh lFk mass)
open lQd
open lNu
open lQd (lXr lWM)
open lNu (lWI)
open lQh (lVd)
open scoped BigOperators Classical
theorem mta(S:Finset (Ideal dJB))
  (hS:∀I∈S,Active I∧ ¬ dual I){B J:ℕ}
  (hord:mass S 1≤J)(hmix:mass S 2≤B):
  ∃G:ODE,lEU G B J∧ ∀I∈S,lFx G I:=by
 have hchoose (I:Ideal dJB):
   ∃G:ODE,I∈S→lEU G (lF2 I 2) (lF2 I 1)∧lFx G I:=by
  by_cases hI:I∈S
  · obtain⟨G,hg⟩:=lVd kW7.proof mdu.proof
     (hS I hI).1 (hS I hI).2
    exact⟨G,fun _=>hg⟩
  · exact⟨1,fun h=>(hI h).elim⟩
 choose G hG using hchoose
 have hp:=lQh.lVQ S G (fun I=>lF2 I 2)
  (fun I=>lF2 I 1) (fun I hI=>(hG I hI).1)
 exact⟨∏I∈S,G I,⟨hp.1,hp.2.1.trans hord,fun j i h=>(hp.2.2 j i h).trans hmix⟩,
  fun I hI=>lQh.lVR hI G (hG I hI).2⟩
end
end mrB
end
section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1500000
namespace mrB
noncomputable section
open Polynomial
open P1 (K p)
open a6C (Jet lEB lF7 gbv atX lFz)
open dHs (dJB ODE lFu)
open lEQ (lEI lEU lFx dual)
open lER (lFa hEX lE5 lET)
open mlU.Bridge (mnh mm6)
open scoped BigOperators Classical
def c2:Prop:=mrH
end
end mrB
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
namespace mrE
noncomputable section
open P1 (p)
open mrB (msM mtl)
open a6C (Jet Shape)
open dHs (dJB toJet)
open lEQ lNt Polynomial
open scoped Classical
open lNt (lNv)
open mh6 (mfR)
private theorem kum:lNt.c3:=
 lQf.dIQ miu.proof miv.proof
theorem sections:lNt.c5:=
 lQg.dIQ miw.proof meu.proof
  mev.proof mew.proof mex.proof
private theorem mti{d m c:ℕ}(hd:0<d)(h:d*m≤c):
  (m:ℚ)≤(c:ℚ)/(d:ℚ):=by
 apply(le_div_iff₀ (by exact_mod_cast hd:(0:ℚ)<(d:ℚ))).mpr
 rw[mul_comm]
 exact_mod_cast h
private theorem ms5{s t:Shape}{P Q:Jet}{A:lEI P s}{B:lEI Q t}
  (G:mlW.mlX A B)(S:Finset (Ideal dJB))(square:Bool)
  (m r:ℕ)(k:Fin 4)(hr:0<r)(hrm:r≤ m)
  (hx:a8L G.agv<p)(hz:G.agv.natDegree<p)
  (hdual:square=true→ ∀I∈S,dual I)
  (hpass:∀I∈S,Active I∧lNK.lNZ P Q I ∧
   ¬ lFx A.equation I∧ ¬ lFx B.equation I∧lFU I P m∧lFU I Q m):
  msM S k≤ mtl s t (a8L G.agv) G.agv.natDegree r m square k:=by
 let x:=a8L G.agv
 let z:=G.agv.natDegree
 let n:=m+1-r
 let d:=if square || (k == 3) then n^2 else n
 have hn:0<n:=by dsimp[n];omega
 have hd:0<d:=by
  unfold d
  split
  · exact Nat.pow_pos hn
  · exact hn
 have hg:0<lNz r k:=by
  fin_cases k<;>first | exact hr | exact Nat.pow_pos hr
 have hh:lNz r k*mass (S.filter (lNs G.agv r)) k≤lNy x z k:=by
  apply lNK.mf8 kW6.proof sections G.agv P Q
   _ r G.mm4 hz hr
  · refine⟨lFw A.equation*G.left,G.mm2.trans ?_⟩
    ring
  · refine⟨lFw B.equation*G.right,G.mna.trans ?_⟩
    ring
  intro I hI
  obtain⟨hm,hf⟩:=Finset.mem_filter.mp hI
  exact⟨(hpass I hm).1,(hpass I hm).2.1,hf⟩
 have hl:d*mass (S.filter fun I=> ¬ lNs G.agv r I) k ≤
   lNC (lND s x z) (lND t x z) k:=by
  apply sections G.left G.right _ _ _ k d G.left_ne G.right_ne G.mm7
   (min_le_right _ _) (min_le_right _ _) G.mm1 G.mm9 hd
  intro I hI
  obtain⟨hm,hf⟩:=Finset.mem_filter.mp hI
  obtain⟨ha,_,hA,hB,hP,hQ⟩:=hpass I hm
  rw[G.mm2] at hP
  rw[G.mna] at hQ
  have hlP:=kum G.agv G.left I m r G.mm4 hx hz ha hr hrm hf
   (lNv ha.prime _ _ m hA hP)
  have hlQ:=kum G.agv G.right I m r G.mm4 hx hz ha hr hrm hf
   (lNv ha.prime _ _ m hB hQ)
  have hlen:=kW6.proof G.left G.right I ha n hn hlP hlQ
  refine⟨ha,fun hdegree=> ?_⟩
  by_cases hIdual:dual I
  · rw[ite_eq_left hIdual] at hlen
    apply le_trans _ hlen
    apply Nat.cast_le.mpr
    unfold d
    split
    · exact le_rfl
    · simpa only[pow_two,mul_one] using Nat.mul_le_mul_left n (show 1≤n by omega)
  · have hs:square=false:=Bool.eq_false_iff.mpr fun he=>hIdual (hdual he I hm)
    have hk:k≠3:=fun he=>hIdual (show 0<lF2 I 3 by
     rw[←he]
     exact Nat.pos_of_ne_zero hdegree)
    simpa[d,hs,hk,hIdual] using hlen
 have hadd:mass (S.filter (lNs G.agv r)) k +
   mass (S.filter fun I=> ¬ lNs G.agv r I) k=mass S k:=
  Finset.sum_filter_add_sum_filter_not _ _ _
 change (mass S k:ℚ)≤(lNy x z k:ℚ)/lNz r k +
  (lNC (lND s x z) (lND t x z) k:ℚ)/d
 rw[←hadd,Nat.cast_add]
 exact add_le_add (mti hg hh) (mti hd hl)
theorem ms6(s t:Shape)(m:ℕ)(square:Bool)(P Q:Jet)
  (hsB:s.B<p)(hsU:s.U<p)(hP:P≠0)(hQ:Q≠0)
  (hPs:lE5 P s)(hQt:lE5 Q t)(hno:lER.lET P Q)
  (A:lEI P s)(B:lEI Q t)(S:Finset (Ideal dJB))
  (hdual:square=true→ ∀I∈S,dual I)
  (hpass:∀I∈S,Active I∧lNK.lNZ P Q I ∧
   ¬ lFx A.equation I∧ ¬ lFx B.equation I∧lFU I P m∧lFU I Q m):
  ∃x≤ mrB.ms3 s t, ∃z≤ mrB.ms2 s t,
   ∀r,0<r→ r≤ m→ ∀k,msM S k≤ mtl s t x z r m square k:=by
 obtain⟨G⟩:=mlW.mng A B hP hQ hPs hQt hno
 obtain⟨hU,hB,_⟩:=mfR hQ G.mm4 hQt G.mna
 refine⟨a8L G.agv,le_min G.mdd hU,G.agv.natDegree,
  le_min G.mm5 hB, ?_⟩
 intro r hr hrm k
 exact ms5 G S square m r k hr hrm (G.mdd.trans_lt hsU)
  (G.mm5.trans_lt hsB) hdual hpass
end
end mrE
end
end
section
set_option maxHeartbeats 1000000
namespace mrE
noncomputable section
open mrB (ms3 ms2 mr4 mtl)
open a6C (Shape)
open lNt (lNy lNz lNC lND)
private theorem mrM{F:ℕ→ℚ}{l x u:ℕ}{a b c M:ℚ}
  (hl:l≤x)(hu:x≤u)(ha:0≤a)
  (hF:∀y,l≤y→y≤u→F y=a*(y:ℚ)^2+b*(y:ℚ)+c)
  (hL:F l≤M)(hU:F u≤M):F x≤M:=by
 have hl':(l:ℚ)≤x:=by exact_mod_cast hl
 have hu':(x:ℚ)≤u:=by exact_mod_cast hu
 have hchord:=mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu'))
 rw[hF x hl hu]
 rw[hF l le_rfl (hl.trans hu)] at hL
 rw[hF u (hl.trans hu) le_rfl] at hU
 by_cases hs:0≤a*((l:ℚ)+u)+b
 · have h:=mul_nonneg hs (sub_nonneg.mpr hu')
   linarith only[hU,hchord,h]
 · have h:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (sub_nonneg.mpr hl')
   linarith only[hL,hchord,h]
private def mtj(s t:Shape)(a b:ℚ)(k:Fin 4)(x z:ℕ):ℚ:=
 a*(lNy x z k:ℚ)+b*(lNC (lND s x z) (lND t x z) k:ℚ)
private theorem mrU(B C J E:ℕ)(hJ:J≤B):
  ((B*E+C*J-J*E:ℕ):ℚ) =
   (B:ℚ)*E+(C:ℚ)*J-(J:ℚ)*E:=by
 have h:=(Nat.mul_le_mul_right E hJ).trans (Nat.le_add_right (B*E) (C*J))
 simp only[Nat.cast_sub h,Nat.cast_add,Nat.cast_mul]
private theorem mtk(s t:Shape){a b M:ℚ}(hb:0≤b)
  {x z:ℕ}(hz:z≤ ms2 s t)(hsJ:s.J≤ s.B)(htJ:t.J≤t.B)
  (h0:mtj s t a b 0 0 0≤M)
  (hZ:mtj s t a b 0 0 (ms2 s t)≤M)
  (hC:mtj s t a b 0 0 (min (s.B-s.J) (t.B-t.J))≤M):
  mtj s t a b 0 x z≤M:=by
 let C:=min (s.B-s.J) (t.B-t.J)
 let limit:=ms2 s t
 let F (y:ℕ):=mtj s t a b 0 0 y
 have hcS:C≤ s.B-s.J:=min_le_left _ _
 have hcT:C≤t.B-t.J:=min_le_right _ _
 change F z≤M
 by_cases hlow:z≤C
 · refine mrM (F:=F) (l:=0) (u:=C) (a:=0)
    (b:=a-b*((s.J:ℚ)+t.J))
    (c:=b*((s.B:ℚ)*t.J+(t.B:ℚ)*s.J-(s.J:ℚ)*t.J))
    (Nat.zero_le z) hlow le_rfl ?_ h0 hC
   intro y _ hy
   have hsj:s.J≤ s.B-y:=by omega
   have htj:t.J≤t.B-y:=by omega
   change a*(y:ℚ)+b*(((s.B-y)*min t.J (t.B-y) +
    (t.B-y)*min s.J (s.B-y)-min s.J (s.B-y)*min t.J (t.B-y):ℕ):ℚ)=_
   rw[min_eq_left hsj,min_eq_left htj,mrU _ _ _ _ hsj,
    Nat.cast_sub (show y≤ s.B by omega),Nat.cast_sub (show y≤t.B by omega)]
   ring
 · refine mrM (F:=F) (l:=C) (u:=limit) (a:=b)
    (b:=a-b*((s.B:ℚ)+t.B)) (c:=b*(s.B:ℚ)*t.B)
    (by omega) hz hb ?_ hC hZ
   intro y hy hyZ
   have hyS:=hyZ.trans (min_le_left s.B t.B)
   have hyT:=hyZ.trans (min_le_right s.B t.B)
   change a*(y:ℚ)+b*(((s.B-y)*min t.J (t.B-y) +
    (t.B-y)*min s.J (s.B-y)-min s.J (s.B-y)*min t.J (t.B-y):ℕ):ℚ)=_
   rw[mrU _ _ _ _ (min_le_right _ _)]
   rcases min_choice (s.B-s.J) (t.B-t.J) with hc | hc
   · have hj:s.B-y≤ s.J:=by change min (s.B-s.J) (t.B-t.J)≤y at hy;omega
     rw[min_eq_right hj,Nat.cast_sub hyS,Nat.cast_sub hyT]
     ring
   · have hj:t.B-y≤t.J:=by change min (s.B-s.J) (t.B-t.J)≤y at hy;omega
     rw[min_eq_right hj,Nat.cast_sub hyS,Nat.cast_sub hyT]
     ring
private theorem msY(s t:Shape){a b M:ℚ}(hb:0≤b)
  {x z:ℕ}(hx:x≤ ms3 s t)(hsJ:s.J≤ s.B)(htJ:t.J≤t.B)
  (h0:mtj s t a b 1 0 0≤M)
  (hX:mtj s t a b 1 (ms3 s t) 0≤M):
  mtj s t a b 1 x z≤M:=by
 have hmono:mtj s t a b 1 x z≤ mtj s t a b 1 x 0:=by
  change a*(x:ℚ)+b*(((s.U-x)*min t.J (t.B-z) +
   (t.U-x)*min s.J (s.B-z):ℕ):ℚ)≤a*(x:ℚ) +
   b*(((s.U-x)*min t.J (t.B-0)+(t.U-x)*min s.J (s.B-0):ℕ):ℚ)
  simp only[Nat.sub_zero,min_eq_left hsJ,min_eq_left htJ]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
   (Nat.mul_le_mul_left _ (min_le_left _ _))
 apply hmono.trans
 refine mrM (F:=fun y=>mtj s t a b 1 y 0)
  (l:=0) (u:=ms3 s t) (a:=0)
  (b:=a-b*((t.J:ℚ)+s.J)) (c:=b*((s.U:ℚ)*t.J+(t.U:ℚ)*s.J))
  (Nat.zero_le x) hx le_rfl ?_ h0 hX
 intro y _ hy
 change a*(y:ℚ)+b*(((s.U-y)*min t.J (t.B-0) +
  (t.U-y)*min s.J (s.B-0):ℕ):ℚ)=_
 simp only[Nat.sub_zero,min_eq_left hsJ,min_eq_left htJ,Nat.cast_add,Nat.cast_mul,
  Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
  Nat.cast_sub (hy.trans (min_le_right s.U t.U))]
 ring
private theorem msR(s t:Shape){a b M:ℚ}{x z:ℕ}
  (hx:x≤ ms3 s t)(hz:z≤ ms2 s t)
  (hC:∀y,(y=0∨y=ms3 s t)→ ∀w,
   (w=0∨w=ms2 s t)→mtj s t a b 2 y w≤M):
  mtj s t a b 2 x z≤M:=by
 have hform (y w:ℕ) (hy:y≤ ms3 s t) (hw:w≤ ms2 s t):
   mtj s t a b 2 y w =
    a*(2*(y:ℚ)*(w:ℚ)) +
     b*(((s.U:ℚ)-y)*((t.B:ℚ)-w)+((t.U:ℚ)-y)*((s.B:ℚ)-w)):=by
  change a*((2*y*w:ℕ):ℚ) +
   b*(((s.U-y)*(t.B-w)+(t.U-y)*(s.B-w):ℕ):ℚ)=_
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
   Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
   Nat.cast_sub (hy.trans (min_le_right s.U t.U)),
   Nat.cast_sub (hw.trans (min_le_left s.B t.B)),
   Nat.cast_sub (hw.trans (min_le_right s.B t.B))]
 have hxCorner (y:ℕ) (hy:y=0∨y=ms3 s t):
   mtj s t a b 2 y z≤M:=by
  have hy':y≤ ms3 s t:=hy.elim (fun h=>h ▸ Nat.zero_le _) (fun h=>h ▸ le_rfl)
  refine mrM (F:=mtj s t a b 2 y)
   (l:=0) (u:=ms2 s t) (a:=0)
   (b:=2*a*y-b*(((s.U:ℚ)-y)+((t.U:ℚ)-y)))
   (c:=b*(((s.U:ℚ)-y)*t.B+((t.U:ℚ)-y)*s.B))
   (Nat.zero_le z) hz le_rfl ?_ (hC y hy 0 (Or.inl rfl)) (hC y hy _ (Or.inr rfl))
  intro w _ hw
  rw[hform y w hy' hw]
  ring
 refine mrM (F:=fun y=>mtj s t a b 2 y z)
  (l:=0) (u:=ms3 s t) (a:=0)
  (b:=2*a*z-b*(((t.B:ℚ)-z)+((s.B:ℚ)-z)))
  (c:=b*((s.U:ℚ)*((t.B:ℚ)-z)+(t.U:ℚ)*((s.B:ℚ)-z)))
  (Nat.zero_le x) hx le_rfl ?_ (hxCorner 0 (Or.inl rfl)) (hxCorner _ (Or.inr rfl))
 intro y _ hy
 rw[hform y z hy hz]
 ring
private theorem msG(s t:Shape){a b M:ℚ}(ha:0≤a)(hb:0≤b)
  {x z:ℕ}(hx:x≤ ms3 s t)
  (h0:mtj s t a b 3 0 0≤M)
  (hX:mtj s t a b 3 (ms3 s t) 0≤M):
  mtj s t a b 3 x z≤M:=by
 change mtj s t a b 3 x 0≤M
 refine mrM (F:=fun y=>mtj s t a b 3 y 0)
  (l:=0) (u:=ms3 s t) (a:=a+b)
  (b:= -b*((s.U:ℚ)+t.U)) (c:=b*(s.U:ℚ)*t.U)
  (Nat.zero_le x) hx (add_nonneg ha hb) ?_ h0 hX
 intro y _ hy
 change a*((y*y:ℕ):ℚ)+b*(((s.U-y)*(t.U-y):ℕ):ℚ)=_
 simp only[Nat.cast_mul,Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
  Nat.cast_sub (hy.trans (min_le_right s.U t.U))]
 ring
private theorem msw{w:ℚ}(L:List ℚ)(init:ℚ)
  (h:w≤ init∨w∈L):w≤L.foldl max init:=by
 induction L generalizing init with
 | nil=>exact h.resolve_right List.not_mem_nil
 | cons v L ih=>
  apply ih
  rcases h with h | h
  · exact Or.inl (h.trans (le_max_left _ _))
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (le_max_right _ _)
    · exact Or.inr h
private def msX(s t:Shape):List ℕ:=
 [0,ms2 s t,min (ms2 s t) (s.B-s.J),
  min (ms2 s t) (t.B-t.J)]
private theorem msu(s t:Shape):
  min (s.B-s.J) (t.B-t.J)∈msX s t:=by
 let c:=min (s.B-s.J) (t.B-t.J)
 have hc:c≤ ms2 s t:=
  le_min ((min_le_left _ _).trans (Nat.sub_le ..)) ((min_le_right _ _).trans (Nat.sub_le ..))
 rcases min_choice (s.B-s.J) (t.B-t.J) with h | h
 · have he:=min_eq_right (show s.B-s.J≤ ms2 s t from h ▸ hc)
   simp[msX,h,he]
 · have he:=min_eq_right (show t.B-t.J≤ ms2 s t from h ▸ hc)
   simp[msX,h,he]
theorem mtm(s t:Shape){x z r m:ℕ}(square:Bool)(k:Fin 4)
  (hx:x≤ ms3 s t)(hz:z≤ ms2 s t)
  (hsJ:s.J≤ s.B)(htJ:t.J≤t.B):
  mtl s t x z r m square k≤ mr4 s t r m square k:=by
 let a:ℚ:=(lNz r k:ℚ)⁻¹
 let n:=m+1-r
 let d:=if square || (k == 3) then n^2 else n
 let b:ℚ:=(d:ℚ)⁻¹
 have ha:0≤a:=inv_nonneg.mpr (Nat.cast_nonneg _)
 have hb:0≤b:=inv_nonneg.mpr (Nat.cast_nonneg _)
 have hEq (y w:ℕ):mtl s t y w r m square k=mtj s t a b k y w:=by
  simp only[mtl,mtj,a,b,d,n,div_eq_mul_inv,mul_comm]
 have hcorner (y w:ℕ) (hy:y=0∨y=ms3 s t) (hw:w∈msX s t):
   mtj s t a b k y w≤ mr4 s t r m square k:=by
  rw[←hEq]
  apply msw
  refine Or.inr (List.mem_flatMap.mpr ⟨y, ?_,List.mem_map.mpr ⟨w,hw,rfl⟩⟩)
  exact hy.elim (fun h=>by simp[h]) (fun h=>by simp[h])
 rw[hEq]
 have h0:0∈msX s t:=by simp[msX]
 have hZ:ms2 s t∈msX s t:=by simp[msX]
 fin_cases k
 · exact mtk s t hb hz hsJ htJ (hcorner 0 0 (Or.inl rfl) h0)
    (hcorner 0 _ (Or.inl rfl) hZ) (hcorner 0 _ (Or.inl rfl) (msu s t))
 · exact msY s t hb hx hsJ htJ (hcorner 0 0 (Or.inl rfl) h0)
    (hcorner _ 0 (Or.inr rfl) h0)
 · exact msR s t hx hz (fun y hy w hw=>
    hcorner y w hy (hw.elim (fun h=>h ▸ h0) (fun h=>h ▸ hZ)))
 · exact msG s t ha hb hx (hcorner 0 0 (Or.inl rfl) h0)
    (hcorner _ 0 (Or.inr rfl) h0)
end
end mrE
end
section
namespace mrE
open mrB (ms4 mr4)
private theorem msK(v:ℚ)(f:ℕ→ℚ)(L:List ℕ)(init:ℚ)
  (hi:v≤ init)(h:∀j∈L,v≤f j):
  v≤L.foldl (fun a j=>min a (f j)) init:=by
 induction L generalizing init with
 | nil=>exact hi
 | cons j L ih=>
  exact ih _ (le_min hi (h j (List.mem_cons_self ..)))
   (fun i hii=>h i (List.mem_cons_of_mem _ hii))
theorem proof:mrB.c2:=by
 intro s t r square P Q _ _ hsB _ hsU _ hsJ htJ hP hQ hPs hQt hno A B S hdual hpass k
 let m:=r+1
 obtain⟨x,hx,z,hz,ht⟩:=
  ms6 s t m square P Q hsB hsU hP hQ hPs hQt hno A B S hdual hpass
 have bound (j:ℕ) (hj:j< m):
   mrB.msM S k≤ mr4 s t (j+1) m square k:=
  (ht (j+1) (Nat.succ_pos _) hj k).trans (mtm s t square k hx hz hsJ htJ)
 change _≤ ms4 s t r square k
 unfold ms4
 exact msK _ _ _ _ (bound 0 (Nat.succ_pos _))
  (fun j hj=>bound j (List.mem_range.mp hj))
end mrE
end
section
namespace mrC
noncomputable section
open P1 (K p)
open a6C (Jet Shape Seeds FX lFz lF7)
open dHs (dJB CoordinateRing ODE lEV lFu)
open lEQ (ajh lE5)
open lNL (lNI lPm lO9)
open lNM (jetDegree a8L)
open scoped BigOperators
def mrJ(S:Finset (Ideal dJB)):Prop:=
 ∀I∈S,I.IsPrime∧ringKrullDim (CoordinateRing I)=2∧I.height=2∧lNI I
def msk(D:Jet):Fin 3→ℕ:=
 ![jetDegree D,D.natDegree,a8L D]
def msq(D:Finset Jet)(j:Fin 3):ℕ:=
 ∑f∈D,msk f j
def mrz:Prop:=
 ∀(s:Shape) (P:Jet),lE5 P s →
  ∀j a,lE5 (lF7 j a P) s
end
end mrC
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1200000
namespace mrC
noncomputable section
open P1 (K p)
section
open a6C dHs lEQ lNL lES Polynomial
open lER (lFa lFH lFJ lFK lFI)
open scoped BigOperators Classical
open mlV (mnc mnd mlY mm3)
theorem ms9{P Q:Jet}(hp:lE3 P Q){s t:Shape}
  (hs:s.J≤ s.B)(ht:t.J≤t.B)(hP:lE5 P s)(hQ:lE5 Q t):
  ∃S:Finset (Ideal dJB),mrJ S∧ajh S (lPm s t) ∧
   ∀z R,gbv P z R=0→ gbv Q z R=0→ ∃I∈S,lEV I z R:=by
 obtain⟨S,hS,hcover⟩:=lNN.proof _ _ hp
 obtain⟨hfinite,hfits⟩:=mnc _ _ hp s t hs ht hP hQ S hS
 refine⟨S, ?_,hfits,hcover⟩
 intro I hI
 obtain⟨hprime,hdim,hrow,hcut⟩:=hS I hI
 exact⟨hprime,hdim,mlY hp hprime hdim hrow hcut,hfinite I hI⟩
theorem msW(f:Equation)(hi:Irreducible f)
  (hd:0<f.natDegree)(hp:f.natDegree<p):
  ∃S:Finset (Ideal dJB),mrJ S ∧
   ajh S (lO9 (lFV f) f.natDegree) ∧
   ∀z R,lFe f z R=0→ ∃I∈S,lEV I z R:=by
 obtain⟨S,hS,hf,hc⟩:=mm3 f hi hd hp
 exact⟨S,fun I hI=>⟨(hS I hI).1,(hS I hI).2.1,(hS I hI).2.2.1,
  (hS I hI).2.2.2.1⟩,hf,hc⟩
theorem collect{α:Type*}(D:Finset α)
  (budget:α→Fin 4→ℕ)(T:α→K→(Polynomial K)→ Prop)
  (h:∀d∈D, ∃S:Finset (Ideal dJB),mrJ S∧ajh S (budget d) ∧
   ∀z R,T d z R→ ∃I∈S,lEV I z R):
  ∃S:Finset (Ideal dJB),mrJ S∧ajh S (fun k=> ∑d∈D,budget d k) ∧
   ∀d∈D, ∀z R,T d z R→ ∃I∈S,lEV I z R:=by
 classical
 let C (d:α):=if hd:d∈D then Classical.choose (h d hd) else ∅
 have hC (d:α) (hd:d∈D):
   mrJ (C d)∧ajh (C d) (budget d) ∧
   ∀z R,T d z R→ ∃I∈C d,lEV I z R:=by
  simpa only[C,dite_eq_left hd] using Classical.choose_spec (h d hd)
 refine⟨D.biUnion C, ?_, ?_, ?_⟩
 · intro I hI
   obtain⟨d,hd,hi⟩:=Finset.mem_biUnion.mp hI
   exact(hC d hd).1 I hi
 · intro k
   exact(lGg D C (fun I=>lF2 I k)).trans
    (Finset.sum_le_sum fun d hd=>(hC d hd).2.1 k)
 · intro d hd z R hr
   obtain⟨I,hI,hone⟩:=(hC d hd).2.2 z R hr
   exact⟨I,Finset.mem_biUnion.mpr ⟨d,hd,hI⟩,hone⟩
end
section
open mrB (msa)
open a6C dHs lEQ lES Polynomial UniqueFactorizationMonoid
open lNM (lOu lPo jetDegree a8L lPv lOD lPw lPx lOC)
open mk3 (view mld mlK mlJ mk6)
open mdw (mc8 md0 md1)
open lER (lFv)
open scoped BigOperators Classical
open lNM (lPs lOk)
open lNM (lOt)
open mk3 (mla mk9)
structure mrK{P:Jet} {s:Shape} (A:lEI P s) where
 content:Seeds
 row:Jet
 mr0:content≠0
 mrZ:content.totalDegree≤ s.U
 lLB:row≠0
 mtf:row∣P
 mte:lE5 row s
 mtb:A.residual=C (C content)*row
 primitive:∀b:Seeds,C (C b)∣row→IsUnit b
 msT:∀g:ODE,Irreducible (lFw g)→ ¬ lFw g∣row
 covers:∀z S,gbv P z S=0 →
  lFz z content=0∨lFu A.equation S=0∨gbv row z S=0
theorem aha{P:Jet}{s:Shape}(hP:P≠0)(hc:lE5 P s)(A:lEI P s):
  Nonempty (mrK A):=by
 have hr:A.residual≠0:=fun hz=>hP (by rw[A.factorization,hz,mul_zero])
 have hd:A.residual∣P:=⟨_,A.factorization.trans (mul_comm _ _)⟩
 obtain⟨a,R,he,hprim⟩:=lOu A.residual hr
 have hm:(C (C a)*R:Jet)≠0:=he ▸ hr
 have hR:=(show R∣A.residual from ⟨_,he.trans (mul_comm _ _)⟩)
 refine⟨⟨a,R,by simpa using left_ne_zero_of_mul hm,
  lPs hP hc ((show C (C a)∣A.residual from ⟨R,he⟩).trans hd),
  right_ne_zero_of_mul hm,hR.trans hd,lOk hP hc (hR.trans hd),
  he,hprim,fun g hg hgR=>A.lGf g hg (hgR.trans hR), ?_⟩⟩
 intro z S h
 have H:=congrArg (dKQ z S) (A.factorization.trans (congrArg (lFw A.equation * ·) he))
 change dKQ z S P=0 at h
 rw[h,map_mul,map_mul] at H
 change 0=dKQ z S (lFv A.equation) *
  (dKQ z S (mc8 a)*dKQ z S R) at H
 rw[md0,md1,eq_comm,mul_eq_zero,mul_eq_zero] at H
 rcases H with h | h | h
 · exact Or.inr (Or.inl h)
 · exact Or.inl h
 · exact Or.inr (Or.inr h)
theorem msl{P Q:Jet}(hP:P≠0)(hQ:Q≠0)(j:Fin 3):
  msk (P*Q) j=msk P j+msk Q j:=by
 fin_cases j
 · exact lOD hP hQ
 · exact natDegree_mul hP hQ
 · exact lPw hP hQ
private theorem msn(j:Fin 3):msk 1 j=0:=by
 fin_cases j
 · exact lOC (1:Equation) |>.trans natDegree_one
 · exact natDegree_one
 · exact lPx (1:Seeds) |>.trans MvPolynomial.totalDegree_one
theorem mso{P:Jet}(hP:P≠0)(r:ℕ)(j:Fin 3):
  msk (P^r) j=r*msk P j:=by
 induction r with
 | zero=>simp[msn]
 | succ r ih=>
  rw[pow_succ,msl (pow_ne_zero _ hP) hP,ih,Nat.succ_mul]
theorem msp{S:Finset Jet}{f:Jet→Jet}(hf:∀d∈S,f d≠0)(j:Fin 3):
  msk (∏d∈S,f d) j= ∑d∈S,msk (f d) j:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[msn]
 | insert d S hd ih=>
  have hS:∀e∈S,f e≠0:=fun e he=>hf e (Finset.mem_insert_of_mem he)
  rw[Finset.prod_insert hd,Finset.sum_insert hd,
   msl (hf d (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hS),ih hS]
theorem msm{P Q:Jet}(hQ:Q≠0)(hd:P∣Q)(j:Fin 3):
  msk P j≤ msk Q j:=by
 obtain⟨T,rfl⟩:=hd
 rw[msl (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)]
 exact Nat.le_add_right _ _
theorem mrS(P:Jet)(s:Shape):
  lE5 P s↔ ∀j,msk P j≤ msa s j:=by
 rw[lPo]
 constructor
 · rintro ⟨hB,hJ,hU⟩ j
   fin_cases j<;>assumption
 · intro h
   exact⟨h 0,h 1,h 2⟩
def msZ(P:Jet):Shape:=
 ⟨0,msk P 0,msk P 1,msk P 2⟩
theorem ms1(P:Jet):lE5 P (msZ P):=by
 apply(mrS _ _).mpr
 intro j
 fin_cases j<;>exact le_rfl
theorem ms0{P:Jet}(hP:P≠0):(msZ P).J≤(msZ P).B:=by
 have hc:(P.coeff P.natDegree).coeff P.leadingCoeff.natDegree≠0:=by
  rw[coeff_natDegree,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
 exact(Nat.le_add_left _ _).trans ((ms1 P) _ _ hc).1
theorem msr{D E:Finset Jet}(h:D⊆E)(j:Fin 3):
  msq D j≤ msq E j:=
 Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)
structure mry(P:Jet) (D:Finset Jet):Prop where
 factors:∀f∈D,Irreducible f∧f∣P∧lFd f ∧
  f∉Set.range mc8∧f∉Set.range lFv
 pairwise:(D:Set Jet).Pairwise IsRelPrime
theorem mry.mono{P:Jet}{D E:Finset Jet}(h:mry P E)(he:D⊆E):
  mry P D:=
 ⟨fun f hf=>h.factors f (he hf),h.pairwise.mono he⟩
theorem msB{P:Jet}{s:Shape}{A:lEI P s}(R:mrK A):
  ∃D:Finset Jet,mry P D∧(∀j,msq D j≤ msa s j) ∧
   ∀z S,gbv R.row z S=0→ ∃f∈D,gbv f z S=0:=by
 classical
 let _:StrongNormalizationMonoid Jet:=UniqueFactorizationMonoid.strongNormalizationMonoid
 let N:=normalizedFactors R.row
 let D:=N.toFinset
 have hmem (f:Jet) (hf:f∈D):f∈N:=Multiset.mem_toFinset.mp hf
 have hirr (f:Jet) (hf:f∈D):Irreducible f:=
  irreducible_of_normalized_factor f (hmem f hf)
 have hdvd (f:Jet) (hf:f∈D):f∣R.row:=dvd_of_mem_normalizedFactors (hmem f hf)
 have hprod:(∏f∈D,f)∣R.row:=
  (Multiset.toFinset_prod_dvd_prod N).trans (prod_normalizedFactors R.lLB).dvd
 refine⟨D,⟨?_, ?_⟩, ?_, ?_⟩
 · intro f hf
   have hfix:f∉Set.range lFv:=by
    rintro ⟨g,rfl⟩
    exact R.msT g (hirr _ hf) (hdvd _ hf)
   have hseed:f∉Set.range mc8:=by
    rintro ⟨a,rfl⟩
    exact(hirr _ hf).not_isUnit (isUnit_C.mpr (isUnit_C.mpr (R.primitive a (hdvd _ hf))))
   exact⟨hirr f hf,(hdvd f hf).trans R.mtf,
    by_contra (fun h=>hfix (by
     obtain⟨g,hg⟩:=lOt f h
     exact⟨g,hg.symm⟩)),hseed,hfix⟩
 · intro f hf g hg hne
   exact(hirr f hf).isRelPrime_iff_not_dvd.mpr fun hd=>
    hne (normalizedFactors_eq_of_dvd R.row f (hmem _ hf) g (hmem _ hg) hd)
 · intro j
   calc
    _=msk (∏f∈D,id f) j:=
     (msp (f:=id) (fun f hf=>(hirr f hf).ne_zero) j).symm
    _≤ msk R.row j:=msm R.lLB hprod j
    _≤_:=(mrS _ _).mp R.mte j
 · intro z S hz
   change dKQ z S R.row=0 at hz
   have hm:=map_dvd (dKQ z S) (prod_normalizedFactors R.lLB).symm.dvd
   change dKQ z S R.row∣dKQ z S N.prod at hm
   rw[hz,zero_dvd_iff,map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hm
   obtain⟨f,hf,he⟩:=hm
   exact⟨f,Multiset.mem_toFinset.mpr hf,he⟩
theorem msz{D R:Jet}{s:Shape}(hi:Irreducible D)(hseed:lFd D)
  (hR:R≠0)(hcap:lE5 R s)(hsmall:s.U<p){e:ℕ}
  (hall:∀i a,a≤e→D∣lF7 i a R):D^(e+1)∣R:=by
 obtain⟨i,hpos⟩:=mld D hseed
 have hD:D∣R:=by
  apply(map_dvd_iff (view i)).mp
  simpa only[mlK,hasseDeriv_zero'] using
   (map_dvd_iff (view i)).mpr (hall i 0 (Nat.zero_le _))
 have hbound:(view i D).natDegree<p:=
  ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hD)
   ((view i).map_ne_zero_iff.mpr hR)).trans
    (mlJ i R s.U ((lPv _ _).mp ((lPo _ _).mp hcap).2.2))).trans_lt hsmall
 let:CharP FX p:=charP_of_injective_ringHom dLt.injective p
 let:CharP mk6 p:=charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
 have hirr:Irreducible (view i D):=(MulEquiv.irreducible_iff (view i)).mpr hi
 have hprime:Prime (view i D):=UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
 apply(map_dvd_iff (view i)).mp
 rw[map_pow]
 apply mla hprime (mk9 _ hpos hbound)
 intro a ha
 rw[←mlK]
 exact(map_dvd_iff (view i)).mpr (hall i a (Nat.le_of_lt_succ ha))
theorem mtd{P R:Jet}{D:Finset Jet}(hD:mry P D)
  {s:Shape}(hR:R≠0)(hcap:lE5 R s)(hsmall:s.U<p)
  (e:ℕ)(hall:∀f∈D, ∀i a,a≤e→f∣lF7 i a R)(j:Fin 3):
  msq D j≤ msa s j/(e+1):=by
 have hprod:(∏f∈D,f^(e+1))∣R:=by
  apply Finset.prod_dvd_of_isRelPrime
  · intro f hf g hg hne
    exact(hD.pairwise hf hg hne).pow_left.pow_right
  · intro f hf
    exact msz (hD.factors f hf).1 (hD.factors f hf).2.2.1 hR hcap hsmall (hall f hf)
 apply(Nat.le_div_iff_mul_le (Nat.succ_pos e)).mpr
 rw[Nat.mul_comm,msq,Finset.mul_sum]
 calc
  _=msk (∏f∈D,f^(e+1)) j:=by
   rw[msp (fun f hf=>pow_ne_zero _ (hD.factors f hf).1.ne_zero)]
   exact Finset.sum_congr rfl fun f hf=>
    (mso (hD.factors f hf).1.ne_zero _ j).symm
  _≤ msk R j:=msm hR hprod j
  _≤_:=(mrS _ _).mp hcap j
end
end
end mrC
end
section
set_option maxHeartbeats 1000000
namespace mrC
noncomputable section
open mrB (msD msC)
open a6C (Jet Shape)
open lNL (lPm lO9)
open scoped BigOperators Classical
def mss(s:Shape)(k:Fin 4)(f:Jet):ℕ:=
 ∑j,msD s k j*msk f j
def weightedDegree(w:Fin 3→ℕ)(D:Finset Jet):ℕ:=
 ∑j,w j*msq D j
theorem mtA(w:Fin 3→ℕ)(D:Finset Jet):
  weightedDegree w D= ∑f∈D, ∑j,w j*msk f j:=by
 unfold weightedDegree msq
 simp_rw [Finset.mul_sum]
 rw[Finset.sum_comm]
theorem mtc(f:Jet)(s:Shape)(hs:s.J≤ s.B)(k:Fin 4):
  lPm (msZ f) s k=mss s k f:=by
 fin_cases k
 · simp only[lPm,mss,Fin.sum_univ_three,msD,msZ]
   change msk f 0*s.J+s.B*msk f 1-msk f 1*s.J =
    s.J*msk f 0+(s.B-s.J)*msk f 1+0*msk f 2
   have hm:=Nat.mul_le_mul_right (msk f 1) hs
   rw[Nat.mul_comm (msk f 1) s.J,Nat.add_sub_assoc hm, ←Nat.sub_mul]
   ring
 · change _= ∑j,msD s 1 j*msk f j
   rw[Fin.sum_univ_three]
   change msk f 2*s.J+s.U*msk f 1 =
    0*msk f 0+s.U*msk f 1+s.J*msk f 2
   ring
 · change _= ∑j,msD s 2 j*msk f j
   rw[Fin.sum_univ_three]
   change msk f 2*s.B+s.U*msk f 0 =
    s.U*msk f 0+0*msk f 1+s.B*msk f 2
   ring
 · change _= ∑j,msD s 3 j*msk f j
   rw[Fin.sum_univ_three]
   change msk f 2*s.U=0*msk f 0+0*msk f 1+s.U*msk f 2
   ring
theorem mtw{D T:Finset Jet}(hT:T⊆D)(cap old:Fin 3→ℕ)
  (s:Shape)(k:Fin 4)(hcap:∀j,msq D j≤cap j):
  (∑f∈D \ T,mss s k f) +
   weightedDegree (fun j=>max (old j) (msD s k j)) T ≤
   weightedDegree old D+msC cap old s k:=by
 classical
 let w:=fun j=>max (old j) (msD s k j)
 have hadd (j:Fin 3):old j+(w j-old j)=w j:=
  Nat.add_sub_of_le (le_max_left _ _)
 calc
  _≤weightedDegree w (D \ T)+weightedDegree w T:=by
   apply Nat.add_le_add_right
   rw[mtA]
   exact Finset.sum_le_sum fun f _=>
    Finset.sum_le_sum fun j _=>Nat.mul_le_mul_right _ (le_max_right _ _)
  _=weightedDegree w D:=by
   simp only[mtA]
   exact Finset.sum_sdiff hT
  _=weightedDegree old D + ∑j,(w j-old j)*msq D j:=by
   unfold weightedDegree
   rw[←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun j _=>by rw[←Nat.add_mul,hadd]
  _≤_:=Nat.add_le_add_left
   (Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hcap j)) _
theorem avy(D:Finset Jet)(cap:Fin 3→ℕ)
  (hcap:∀j,msq D j≤cap j)(k:Fin 4):
  (∑f∈D,lO9 (msk f 2) (msk f 0) k) ≤
   lO9 (cap 2) (cap 0) k:=by
 fin_cases k
 · exact hcap 0
 · exact hcap 2
 · change (∑f∈D,2*msk f 2*msk f 0)≤2*cap 2*cap 0
   calc
    _≤ ∑f∈D,2*msk f 2*cap 0:=by
     exact Finset.sum_le_sum fun f hf=>Nat.mul_le_mul_left _
      ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) hf).trans (hcap 0))
    _=(2*msq D 2)*cap 0:=by rw[msq,Finset.mul_sum,Finset.sum_mul]
    _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hcap 2))
 · change (∑f∈D,msk f 2*msk f 2)≤cap 2*cap 2
   calc
    _≤ ∑f∈D,msk f 2*cap 2:=by
     exact Finset.sum_le_sum fun f hf=>Nat.mul_le_mul_left _
      ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) hf).trans (hcap 2))
    _=msq D 2*cap 2:=(Finset.sum_mul _ _ _).symm
    _≤_:=Nat.mul_le_mul_right _ (hcap 2)
end
end mrC
end
section
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1400000
namespace mrC
noncomputable section
open P1 (K p)
open mrB (msC msD msa)
open a6C dHs lEQ lNL lES Polynomial
open lER (lET)
open lNM (lOC lPu)
open scoped BigOperators Classical
open mdw (md5)
theorem msE{f C:Jet}(hf:Irreducible f)(hd:¬ f∣C):
  lE3 f C:=
 ⟨hf.ne_zero,fun h=>hd (h ▸ dvd_zero _),fun _ hD hDf hDC=>
  hd ((hD.associated_of_dvd hf hDf).dvd'.trans hDC)⟩
theorem mtx{P Q:Jet}{t:Shape}{D:Finset Jet}
  (hD:mry P D)(hnc:lET P Q)
  (hQc:lE5 Q t)(hJB:t.J≤t.B)(hB:t.B<p)(hQ:Q≠0)
  (f:Jet)(hf:f∈D):
  ∃S:Finset (Ideal dJB),mrJ S ∧
   ajh S (fun k=>mss t k f+lO9 (msk f 2) (msk f 0) k) ∧
   ∀z R,(gbv f z R=0∧gbv Q z R=0)→ ∃I∈S,lEV I z R:=by
 obtain⟨hi,hPf,_,hs,hfix⟩:=hD.factors f hf
 by_cases hd:f∣Q
 · have hv:f.natDegree=0:=by
    by_contra h
    exact hfix (hnc f hi hPf hd (Nat.pos_of_ne_zero h))
   obtain⟨hc,hirr,hpos⟩:=md5 hi hv hs
   have hdegrees:msk f 0=(f.coeff 0).natDegree ∧
     msk f 2=lFV (f.coeff 0):=
    ⟨(congrArg lNM.jetDegree hc).symm.trans (lOC _),
    (congrArg lNM.a8L hc).symm.trans (lPu _)⟩
   have hsmall:(f.coeff 0).natDegree<p:=by
    rw[←hdegrees.1]
    exact((msm hQ hd 0).trans ((mrS _ _).mp hQc 0)).trans_lt hB
   obtain⟨S,hG,hF,hC⟩:=msW _ hirr hpos hsmall
   refine⟨S,hG,fun k=>(hF k).trans ?_,fun z R h=>hC z R ?_⟩
   · rw[hdegrees.1,hdegrees.2]
     exact Nat.le_add_left _ _
   · have hz:=h.1
     rw[←hc] at hz
     simpa[gbv,lFe] using hz
 · obtain⟨S,hG,hF,hC⟩:=
    ms9 (msE hi hd) (ms0 hi.ne_zero) hJB (ms1 f) hQc
   refine⟨S,hG,fun k=>(hF k).trans ?_,fun z R h=>hC z R h.1 h.2⟩
   rw[mtc f t hJB]
   exact Nat.le_add_right _ _
end
end mrC
end
section
namespace mrC
def c2:Prop:=mrz
end mrC
end
section
namespace mrD
open a6C (FX Seeds Jet lF7)
open kbD (translation kfS mapCoeffs l5B)
private theorem l6V(i:Fin 2)(r:ℕ)(P:Seeds):
  (kfS i r P).totalDegree≤P.totalDegree:=by
 classical
 let g:Fin 2→MvPolynomial (Option (Fin 2)) FX:=
  fun j=>MvPolynomial.X (some j)+if j=i then MvPolynomial.X none else 0
 let f:Seeds →ₐ[FX] MvPolynomial (Option (Fin 2)) FX:=MvPolynomial.aeval g
 have htrans:translation i=(MvPolynomial.optionEquivLeft FX (Fin 2)).toAlgHom.comp f:=by
  apply MvPolynomial.algHom_ext
  intro j
  by_cases hj:j=i<;>simp[translation,f,g,hj]
 have hg (j:Fin 2):(g j).totalDegree≤1:=by
  by_cases hj:j=i
  · simpa[g,hj] using (MvPolynomial.totalDegree_add
     (MvPolynomial.X (some j):MvPolynomial (Option (Fin 2)) FX)
     (MvPolynomial.X none))
  · simp[g,hj]
 have hf:(f P).totalDegree≤P.totalDegree:=by
  conv_lhs=>rw[P.as_sum]
  rw[map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  change (MvPolynomial.aeval g (MvPolynomial.monomial m (P.coeff m))).totalDegree≤_
  rw[MvPolynomial.aeval_monomial]
  refine(MvPolynomial.totalDegree_mul _ _).trans ?_
  rw[MvPolynomial.algebraMap_eq,MvPolynomial.totalDegree_C,zero_add,Finsupp.prod]
  refine(MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun j _=> ?_)) (MvPolynomial.le_totalDegree hm)
  exact(MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) (hg j))
 change ((translation i P).coeff r).totalDegree≤_
 rw[htrans]
 exact(MvPolynomial.totalDegree_coeff_optionEquivLeft_le FX (Fin 2) (f P) r).trans hf
private theorem mly(i:Fin 2)(r:ℕ)(P:Jet)(j k:ℕ):
  ((lF7 i r P).coeff j).coeff k=kfS i r ((P.coeff j).coeff k):=by
 change ((mapCoeffs (mapCoeffs (kfS i r)) P).coeff j).coeff k=_
 rw[l5B,l5B]
theorem proof:mrC.c2:=by
 intro s P hP i r j k hc
 rw[mly] at hc ⊢
 have hsource:(P.coeff j).coeff k≠0:=by
  intro hz
  exact hc (by rw[hz,map_zero])
 obtain⟨hB,hJ,hU⟩:=hP j k hsource
 exact⟨hB,hJ,(l6V i r _).trans hU⟩
end mrD
end
end
section
namespace mrF
noncomputable section
open Polynomial Finset
open P1 (K I node)
open dZV (Row extend embed)
open lXP (lXS)
open kW5
open lXR (lYb hM3)
def mix(b j:ℕ)(a v:ℚ):ℚ:=(↑(b-j:ℕ):ℚ)*v+j*a
theorem msQ{b j:ℕ}(h:j≤b)(a v:ℚ):
  mix b j a v=(b:ℚ)*v+j*(a-v):=by
 unfold mix
 rw[Nat.cast_sub h]
 ring
theorem mrT{b j a v:ℕ}(h:j≤b)(hv:v≤a):
  (MvPolynomial.cappedDegreeMixedVolume b j a v:ℚ)=mix b j a v:=by
 rw[MvPolynomial.cappedDegreeMixedVolume_eq h hv,mix]
 push_cast
 rfl
end
end mrF
end
section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace mrF
noncomputable section
open Polynomial PolynomialDifferential
open P1 (K I node p)
open dZV (Row lEy extend embed j4k)
open lXP (lXS)
open kW5
open a6C (dLt)
open lXR (power lYb hM3)
open scoped BigOperators
open mjH (mkM lXX)
private theorem mts{f:Row 2}{S:(Polynomial K)}{d:ℕ}
  (hd:d<p)(hS:lXS 1 f (extend S)):
  MvPolynomial.aeval (aAN (extend S)) (initialJetSeparant center (aeX f))≠0 ∧
  ∀j≤d,rationalTaylorCoefficient center (aeX f) (aAN (extend S)) j =
   (Polynomial.taylor center (S.map dLt)).coeff j:=by
 let P:=(extend S).map constants
 have hsol:differentialSpecialization (aeX f) P=0:=by
  change differentialSpecialization (aeX f) ((extend S).map constants)=0
  rw[aeX, ←map_differentialSpecialization,mjH.mkM,hS.1,Polynomial.map_zero]
 have hsf:differentialSpecialization (PolynomialDifferential.separant (flatten f) 1) (extend S)≠0:=by
  change differentialSpecialization
   (MvPolynomial.pderiv (some 1) ((MvPolynomial.optionEquivRight lEy (Fin 2)).symm f)) _≠0
  rw[←MvPolynomial.optionEquivRight_symm_pderiv]
  exact(mjH.mkM (MvPolynomial.pderiv 1 f) _).substr hS.2
 have hsep:jetEvaluation (PolynomialDifferential.separant (aeX f) (Fin.last 1))
   center (aAN (extend S))≠0:=by
  change jetEvaluation (PolynomialDifferential.separant (aeX f) 1) center (aAN (extend S))≠0
  rw[aAN, ←eval_differentialSpecialization,aeX, ←map_separant,
   ←map_differentialSpecialization,mjH.lXX]
  exact fun he=>hsf (toCenter_inj (he.trans (map_zero _).symm))
 refine⟨by rwa[aeval_initialJetSeparant], ?_⟩
 have hcharG:CharP lEy p:=charP_of_injective_ringHom embed.injective p
 have:CharP lXN p:=charP_of_injective_ringHom constants.injective p
 have hP:P=S.map dLt:=by
  change (extend S).map constants=_
  rw[Polynomial.map_map]
  rfl
 intro j hj
 rw[←hP]
 refine rationalTaylorCoefficient_eq_solution center (aeX f) P hsol hsep j (fun i hi ht=> ?_)
 rw[Nat.choose_one_right]
 intro hz
 exact(not_le_of_gt ((ht.trans hj).trans_lt hd))
  (Nat.le_of_dvd (by omega:0< i) ((CharP.cast_eq_zero_iff lXN p i).mp hz))
private theorem mtp(f:Row 2){B J t:ℕ}(hJ:0<J)
  (hB:f.totalDegree≤B)(hj:f.degreeOf 1≤J)(j:Fin (t+1)):
  commonTaylorNumerator center (aeX f) (power t) j ∈
   MvPolynomial.restrictCappedDegree (Fin 2) lXN 1 (lYb t B) (hM3 t B J):=by
 let Q:=aeX f
 let N:=commonTaylorNumerator center Q (power t) j
 have hτ:TaylorExponentSufficient 1 (t+1) (power t):=
  taylorExponentSufficient_firstOrder_tight t
 have htot:N.totalDegree≤lYb t B:=
  (totalDegree_commonTaylorNumerator_le center Q (hτ j)).trans
   (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ((lRy f).trans hB) 1)) 1)
 exact kXL _ htot (le_min
  ((MvPolynomial.degreeOf_le_totalDegree _ _).trans htot)
  ((degreeOf_commonTaylorNumerator_firstOrder_le center Q J (t+1) (power t) hτ
   ((lXU f).trans hj) j).trans (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _)))
private theorem mto(f:Row 2){B J t:ℕ}
  (hB:f.totalDegree≤B)(hj:f.degreeOf 1≤J):
  initialJetSeparant center (aeX f)^power t ∈
   MvPolynomial.restrictCappedDegree (Fin 2) lXN 1 (lYb t B) (hM3 t B J):=by
 let Q:=aeX f
 let D:=initialJetSeparant center Q^power t
 have hD₀:D.totalDegree≤lYb t B:=
  (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _
   ((totalDegree_initialJetSeparant_le center Q).trans
    (Nat.sub_le_sub_right ((lRy f).trans hB) 1))).trans (Nat.le_add_left _ _))
 have hD₁:D.degreeOf 1≤power t*(J-1):=
  (MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _
   ((degreeOf_initialJetSeparant_le center Q).trans
    (Nat.sub_le_sub_right ((lXU f).trans hj) 1)))
 exact kXL D hD₀ (le_min
  ((MvPolynomial.degreeOf_le_totalDegree _ _).trans hD₀) (hD₁.trans (Nat.le_add_right _ _)))
theorem mtn(f:Row 2){d t B J:ℕ}(hd:d<p)(ht:t≤d)
  (hJ:0<J)(hB:f.totalDegree≤B)(hj:f.degreeOf 1≤J)
  (agI:Finset I)(hs:d≤agI.card+t)(w:I→K)(i:I):
  ∃cut:MvPolynomial (Fin 2) lXN,
   cut∈MvPolynomial.restrictCappedDegree (Fin 2) lXN 1 (lYb t B) (hM3 t B J) ∧
   ∀S:(Polynomial K),S.natDegree≤d→lXS 1 f (extend S) →
    (∀j∈agI,S.eval (node j)=w j) →
    (MvPolynomial.aeval (aAN (extend S)) cut=0↔S.eval (node i)=w i):=by
 classical
 obtain⟨c,a,ha⟩:=mnm.mnv agI d t hs w (node i)
 let Q:=aeX f
 let D:=initialJetSeparant center Q^power t
 let N (j:Fin (t+1)):=commonTaylorNumerator center Q (power t) j
 let cut:=MvPolynomial.C (c-dLt (w i))*D + ∑j,MvPolynomial.C (a j)*N j
 have hτ:TaylorExponentSufficient 1 (t+1) (power t):=
  taylorExponentSufficient_firstOrder_tight t
 refine⟨cut, ?_, ?_⟩
 · dsimp only[cut]
   apply Submodule.add_mem
   · rw[←MvPolynomial.smul_eq_C_mul]
     exact Submodule.smul_mem _ _ (mto f hB hj)
   · apply Submodule.sum_mem
     intro j _
     rw[←MvPolynomial.smul_eq_C_mul]
     exact Submodule.smul_mem _ _ (mtp f hJ hB hj j)
 · intro S hS hreg hnodes
   obtain⟨hsep,hcoef⟩:=mts hd hreg
   have hval:=ha (S.map dLt) (Polynomial.natDegree_map_le.trans hS)
    (fun j hj=>by rw[Polynomial.eval_map_apply,hnodes j hj])
   change (S.map dLt).eval (dLt (node i))=_ at hval
   rw[Polynomial.eval_map_apply] at hval
   let x:=aAN (extend S)
   have he (j:Fin (t+1)):MvPolynomial.aeval x (N j) =
     MvPolynomial.aeval x D*(Polynomial.taylor center (S.map dLt)).coeff j:=by
    dsimp only[N,D]
    rw[aeval_commonTaylorNumerator center Q x (hτ j) hsep,map_pow,
     hcoef _ ((Nat.le_of_lt_succ j.isLt).trans ht)]
   have hdne:MvPolynomial.aeval x D≠0:=by
    dsimp only[D]
    rw[map_pow]
    exact pow_ne_zero _ hsep
   have hc:MvPolynomial.aeval x cut =
     MvPolynomial.aeval x D*(dLt (S.eval (node i))-dLt (w i)):=by
    dsimp only[cut]
    rw[hval,map_add,map_mul,map_sum,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,
     mul_sub,mul_add,Finset.mul_sum]
    simp only[map_mul,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,he]
    have hsum:(∑j:Fin (t+1),a j *
      (MvPolynomial.aeval x D*(Polynomial.taylor center (S.map dLt)).coeff j)) =
      ∑j:Fin (t+1),MvPolynomial.aeval x D *
       (a j*(Polynomial.taylor center (S.map dLt)).coeff j):=
     Finset.sum_congr rfl fun _ _=>by ring
    rw[hsum]
    ring
   change MvPolynomial.aeval x cut=0↔_
   rw[hc,mul_eq_zero,or_iff_right hdne,sub_eq_zero,dLt.injective.eq_iff]
end
end mrF
end
end Merged_UpperBranch4
section Merged_R6960PowerLayers
noncomputable section
set_option maxHeartbeats 1400000
namespace fAU.mrI
open a6C (Shape Jet Equation Seeds FX triangle)
open lER (lE5)
open dHs (lFd)
open lNM (jetDegree a8L jetDegree_le lPv lOD lPw)
open mrC (msk mso msl)
open Polynomial Finset
open scoped BigOperators Classical
open mjD (mkF)
theorem msx{h N W U:ℕ}(hh:0<h)(hw:W<N){G P R:Jet}
  (irr:Irreducible G)(slope:0<G.natDegree)(seeded:lFd G)
  (np:P≠0)(div:G∣P)(small:U<K1.p)
  (bio:∀j i,((P.coeff j).coeff i).totalDegree≤U)
  (alx:∀(i:Fin 2) a,W+2*h*a≤N-1→G∣a6C.lF7 i a R):
  G^(1+(N-1-W)/(2*h))∣R:=by
 apply mk3.proof G P R U _ irr slope seeded np div small bio
 intro i a ha
 apply alx i a
 have le:a≤(N-1-W)/(2*h):=by omega
 have:=(Nat.le_div_iff_mul_le (by omega:0<2*h)).mp le
 rw[Nat.mul_comm a] at this
 omega
def positions(s:Shape)(h W:ℕ)(F:Jet):Finset (ℕ×ℕ):=
 ((range (s.B+1)).product (range (s.J+1))).filter fun a=>
  a.1+a.2+jetDegree F≤s.B∧a.2+F.natDegree≤s.J ∧
  (a.1+a.2+F.leadingCoeff.natDegree+F.natDegree)*(131071-h)≤W+(a.2+F.natDegree)
theorem mcx(s:Shape)(h W:ℕ)(V:Submodule FX Jet)(F:Jet)
  (nf:F≠0)(dvd:∀R∈V,F∣R)(bio:∀R∈V,lE5 R s)
  (aGe:∀R∈V,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree):
  Module.finrank FX V≤(positions s h W F).card*triangle (s.U-a8L F):=by
 classical
 let U:=V.comap (Algebra.lmul FX Jet F)
 let mulF:U →ₗ[FX] V:=(((Algebra.lmul FX Jet F).comp U.subtype).codRestrict V
  (fun Q=>Q.property))
 have eqv:Function.Bijective mulF:=by
  constructor
  · intro x y he
    exact Subtype.ext (mul_left_cancel₀ nf (congrArg Subtype.val he))
  · intro x
    obtain⟨y,hy⟩:=dvd x x.property
    exact⟨⟨y,by change F*y∈V;rw[←hy];exact x.property⟩,Subtype.ext hy.symm⟩
 have cdeg (Q:U):a8L (Q:Jet)≤s.U-a8L F:=by
  by_cases zero:(Q:Jet)=0
  · simp[zero,a8L]
  have hp:a8L (F*(Q:Jet))≤s.U:=by
   apply(lPv ..).2
   intro j i
   by_cases z:(((F*(Q:Jet)).coeff j).coeff i)=0
   · simp[z]
   exact(bio _ Q.property j i z).2.2
  rw[lPw nf zero] at hp
  omega
 let T:=MvPolynomial.restrictTotalDegree (Fin 2) FX (s.U-a8L F)
 let S:=positions s h W F
 let coord (a:S):U →ₗ[FX] Seeds:=
  (((lcoeff Seeds a.val.1).restrictScalars FX).comp
   ((lcoeff Equation a.val.2).restrictScalars FX)).comp U.subtype
 let proj:U →ₗ[FX] (S→T):=LinearMap.pi fun a=>(coord a).codRestrict T (fun Q=>
  (MvPolynomial.mem_restrictTotalDegree ..).2 ((lPv ..).1 (cdeg Q) a.val.2 a.val.1))
 have hz:∀Q:U,proj Q=0→Q=0:=by
  intro Q z
  apply Subtype.ext
  by_contra bad
  have nq:(Q:Jet)≠0:=bad
  let j:=(Q:Jet).natDegree
  let i:=(Q:Jet).leadingCoeff.natDegree
  have coeff:(((Q:Jet).coeff j).coeff i)≠0:=by
   dsimp only[i,j]
   rw[coeff_natDegree,coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nq)
  have jq:=(jetDegree_le (Q:Jet) _).1 le_rfl j i coeff
  have total:jetDegree (F*(Q:Jet))≤s.B:=(jetDegree_le ..).2 (fun v y ne=>(bio _ Q.property v y ne).1)
  rw[lOD nf nq] at total
  have nd:(F*(Q:Jet)).natDegree≤s.J:=by
   let R:=F*(Q:Jet)
   have hn:R≠0:=mul_ne_zero nf nq
   apply(bio R Q.property R.natDegree R.leadingCoeff.natDegree ?_).2.1
   rw[coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  have l:=aGe (F*(Q:Jet)) Q.property (mul_ne_zero nf nq)
  rw[natDegree_mul nf nq] at nd l
  rw[leadingCoeff_mul,natDegree_mul (leadingCoeff_ne_zero.mpr nf) (leadingCoeff_ne_zero.mpr nq)] at l
  have mem:(i,j)∈S:=by
   apply mem_filter.mpr
   refine⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by dsimp[j];omega)⟩,?_,?_,?_⟩
   · omega
   · dsimp[j];omega
   · dsimp[i,j];linarith
  have witness:=congrArg (fun f:S→T=>((f ⟨(i,j),mem⟩:T):Seeds)) z
  exact coeff witness
 have inj:Function.Injective proj:=by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  rw[map_sub,hxy]
  ext a
  exact sub_self _
 let eq:=LinearEquiv.ofBijective mulF eqv
 rw[←eq.finrank_eq]
 calc _≤Module.finrank FX (S→T):=LinearMap.finrank_le_finrank_of_injective inj
    _=_:=by
     let:Module.Free FX T:=Module.Free.of_basis (MvPolynomial.basisRestrictSupport FX _)
     rw[Module.finrank_pi_fintype FX (M:=fun _:S=>T)]
     simp[T,S,mkF]
def msi(s:Shape)(h W slope trim:ℕ):Finset (ℕ×ℕ):=
 ((range (s.B+1)).product (range (s.J+1))).filter fun a=>
  a.2≤a.1∧slope≤a.2∧a.1+trim≤s.B∧a.1*(131071-h)≤W+a.2
theorem fuF(s:Shape)(h W k slope extra u:ℕ)(V:Submodule FX Jet)
  (G:Jet)(g:G≠0)(sg:slope≤G.natDegree)(ug:u≤a8L G)
  (bg:G.natDegree+extra≤jetDegree G)
  (dvd:∀R∈V,G^k∣R)(bio:∀R∈V,lE5 R s)
  (aGe:∀R∈V,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree):
  Module.finrank FX V≤(msi s h W (k*slope) (k*extra)).card *
   (if k*u≤s.U then triangle (s.U-k*u) else 0):=by
 classical
 let F:=G^k
 have nf:F≠0:=pow_ne_zero k g
 have ds:F.natDegree=k*G.natDegree:=natDegree_pow G k
 have du:a8L F=k*a8L G:=mso g k 2
 have db:jetDegree F=k*jetDegree G:=mso g k 0
 have sfit:k*slope≤F.natDegree:=ds ▸ Nat.mul_le_mul_left _ sg
 have bfit:F.natDegree+k*extra≤jetDegree F:=by
  rw[ds,db,←Nat.mul_add];exact Nat.mul_le_mul_left _ bg
 have ufit:k*u≤a8L F:=du ▸ Nat.mul_le_mul_left _ ug
 by_cases zero:s.U<k*u
 · rw[ite_eq_right (Nat.not_le.mpr zero),Nat.mul_zero]
   have sub:V=⊥ := by
    apply bot_unique
    intro R hr
    change R=0
    by_contra nr
    obtain⟨Q,hq⟩:=dvd R hr
    have qn:Q≠0:=right_ne_zero_of_mul (hq ▸ nr)
    have cap:a8L R≤s.U:=(lPv ..).2 (by
     intro j i
     by_cases hz:((R.coeff j).coeff i)=0
     · simp[hz]
     exact(bio R hr j i hz).2.2)
    change R=F*Q at hq
    rw[hq,lPw nf qn] at cap
    omega
   rw[sub,finrank_bot]
 · rw[ite_eq_left (Nat.le_of_not_gt zero)]
   have rank:=mcx s h W V F nf dvd bio aGe
   have card:(positions s h W F).card≤(msi s h W (k*slope) (k*extra)).card:=by
    apply card_le_card_of_injOn (fun a:ℕ×ℕ=>(a.1+a.2+F.natDegree,a.2+F.natDegree))
    · intro a ha
      obtain⟨_,ht,hj,hw⟩:=mem_filter.mp ha
      apply mem_filter.mpr
      dsimp only
      refine⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
       by omega,by omega,by omega, ?_⟩
      exact(Nat.mul_le_mul_right _ (by omega)).trans hw
    · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
      simp only[Prod.mk.injEq,Nat.add_left_inj] at he
      obtain⟨ha,rfl⟩:=he
      simp_all
   have tri:triangle (s.U-a8L F)≤triangle (s.U-k*u):=by
    unfold triangle
    apply Nat.div_le_div_right
    have:=Nat.sub_le_sub_left ufit s.U
    exact Nat.mul_le_mul (by omega) (by omega)
   exact rank.trans (Nat.mul_le_mul card tri)
def fvB(s:Shape)(h N W slope extra u:ℕ):ℕ:=
 let k:=1+(N-1-W)/(2*h)
 (msi s h W (k*slope) (k*extra)).card *
  (if k*u≤s.U then triangle (s.U-k*u) else 0)
theorem msS(s:Shape)(h N slope extra u:ℕ)
  (rows:ℕ→Submodule FX Jet)(G:Jet)(nz:G≠0)
  (sg:slope≤G.natDegree)(ug:u≤a8L G)(bg:G.natDegree+extra≤jetDegree G)
  (bio:∀W<N, ∀R∈rows W,lE5 R s)
  (aGe:∀W<N, ∀R∈rows W,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
  (abd:(∑W∈range N,fvB s h N W slope extra u) <
   ∑W∈range N,Module.finrank FX (rows W)):
  ¬ (∀W<N, ∀R∈rows W,G^(1+(N-1-W)/(2*h))∣R):=by
 intro power
 apply(Nat.not_lt_of_ge (Finset.sum_le_sum (s:=range N) (fun W mem=>
  fuF s h W _ slope extra u (rows W) G nz sg ug bg (power W (mem_range.mp mem))
   (bio W (mem_range.mp mem)) (aGe W (mem_range.mp mem))))) abd
theorem mrN(s:Shape)(h N slope extra u:ℕ)(hh:0<h)
  (rows:ℕ→Submodule FX Jet)(G P:Jet)(irr:Irreducible G)
  (gs:0<G.natDegree)(seeded:lFd G)(np:P≠0)(gp:G∣P)
  (small:s.U<K1.p)(pc:∀j i,((P.coeff j).coeff i).totalDegree≤s.U)
  (sg:slope≤G.natDegree)(ug:u≤a8L G)(bg:G.natDegree+extra≤jetDegree G)
  (bio:∀W<N, ∀R∈rows W,lE5 R s)
  (aGe:∀W<N, ∀R∈rows W,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
  (shift:∀W<N,∀R∈rows W,∀i a,W+2*h*a≤N-1→a6C.lF7 i a R∈rows (N-1))
  (abd:(∑W∈range N,fvB s h N W slope extra u) <
   ∑W∈range N,Module.finrank FX (rows W)):
  ∃Q∈rows (N-1), ¬ G∣Q:=by
 by_contra! shared
 apply msS s h N slope extra u rows G irr.ne_zero sg ug bg bio aGe abd
 intro W hw R hr
 exact msx hh hw irr gs seeded np gp small pc
  (fun i a hsp=>shared _ (shift W hw R hr i a hsp))
end fAU.mrI
end
end Merged_R6960PowerLayers
section Merged_R6960HelperSource
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace fAU.mru
open Finset Polynomial
open a6C (Shape Jet FX L lEB lGd triangle slots lF7 gbv)
open dHs (lFd)
open lNM (a8L jetDegree)
open lER (lE5)
open dZW (dZ0 dZR l4p l4t l4u)
open mnl (mnj aDc)
open mn1 (mnE mo3)
open mn8 (kept)
open mrI (msi fvB)
open mn8 (mpE)
open mn1 (aCw)
open mqV (mri mrg)
def msV(s:Shape)(d c q j:ℕ):ℕ:=
 if c=0 then j/d else min (j/d) ((s.B-q)/c)
theorem msL(s:Shape){d c q j k:ℕ}(hd:0<d)(hq:q≤ s.B):
  k≤ msV s d c q j↔k*d≤j∧q+k*c≤ s.B:=by
 unfold msV
 split
 · rename_i hc
   rw[hc,Nat.mul_zero,Nat.add_zero,Nat.le_div_iff_mul_le hd]
   simp[hq]
 · rename_i hc
   rw[le_min_iff,Nat.le_div_iff_mul_le hd,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)]
   omega
def mr1(s:Shape)(A h r d c v q j:ℕ):ℕ:=
 let C:=kept s.U v (msV s d c q j)
 ∑i∈range (msV s d c q j+1),
  (C i-C (i+1))*(s.m*A+j-q*(131071-h)-2*h*(r+i))
def aaK(s:Shape)(A h r d c v:ℕ):ℕ:=
 lGd s (mr1 s A h r d c v)
def mr8(s:Shape)(A h r:ℕ):ℕ:=s.m*A-2*h*r
private theorem msJ(s:Shape)(h N W d c v:ℕ)(hd:0<d):
  fvB s h N W d c v =
   lGd s fun q j=>
    if q*(131071-h)≤W+j then
     kept s.U v (msV s d c q j) (1+(N-1-W)/(2*h))
    else 0:=by
 classical
 let k:=1+(N-1-W)/(2*h)
 unfold fvB msi
 change (((range (s.B+1)).product (range (s.J+1))).filter (fun a=>
  a.2≤a.1∧k*d≤a.2∧a.1+k*c≤s.B∧a.1*(131071-h)≤W+a.2)).card *
  slots s.U (k*v)=_
 rw[←Nat.nsmul_eq_mul, ←sum_const,sum_filter]
 change (∑a∈range (s.B+1) ×ˢ range (s.J+1),
  if a.2≤a.1∧k*d≤a.2∧a.1+k*c≤s.B∧a.1*(131071-h)≤W+a.2 then slots s.U (k*v) else 0)=_
 rw[sum_product (range (s.B+1)) (range (s.J+1)) (fun a:ℕ×ℕ=>
  if a.2≤a.1∧k*d≤a.2∧a.1+k*c≤s.B∧a.1*(131071-h)≤W+a.2 then slots s.U (k*v) else 0)]
 unfold lGd
 apply sum_congr rfl
 intro q hq
 have hqb:q≤ s.B:=Nat.le_of_lt_succ (mem_range.mp hq)
 rw[←sum_subset (s₁:=range (min q s.J+1)) (s₂:=range (s.J+1))
  (range_mono (Nat.succ_le_succ (min_le_right _ _)))]
 · apply sum_congr rfl
   intro j hj
   have hjq:j≤q:=(Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
   change (if j≤q∧k*d≤j∧q+k*c≤s.B∧q*(131071-h)≤W+j then slots s.U (k*v) else 0) =
    if q*(131071-h)≤W+j then kept s.U v (msV s d c q j) k else 0
   simp only[kept,msL s hd hqb]
   by_cases hw:q*(131071-h)≤W+j
   · simp only[hjq,hw,true_and,and_true,ite_true]
   · simp only[hw,and_false,ite_false]
 · intro j hj hn
   have hq':¬ j≤q:=by
    simp only[mem_range,Nat.lt_succ_iff,le_min_iff] at hj hn
    omega
   simp[hq']
private theorem mr3(s:Shape)(A h r d c v q j:ℕ)(hh:0<h)
  (hk:1≤131071-h)(hj:j≤q):
  let N:=mr8 s A h r
  (∑W∈range N,if q*(131071-h)≤W+j then
   kept s.U v (msV s d c q j) (1+(N-1-W)/(2*h)) else 0) +
  mr1 s A h r d c v q j=triangle s.U*(N+j-q*(131071-h)):=by
 dsimp only
 let N:=mr8 s A h r
 let t:=q*(131071-h)
 let g:=msV s d c q j
 have hq:q≤t:=by simpa[t] using Nat.mul_le_mul_left q hk
 have hjt:j≤t:=hj.trans hq
 have he (i:ℕ):N+0-(t-j)-2*h*(0+i)=s.m*A+j-t-2*h*(r+i):=by
  simp only[Nat.add_zero,Nat.zero_add]
  unfold N mr8
  rw[Nat.mul_add]
  omega
 have eq:=mpE N (2*h) (t-j) 0 s.U v g (Nat.zero_le _) (by omega)
 simp only[Nat.add_zero,Nat.sub_zero,Nat.zero_add] at eq
 have amP:N-(t-j)=N+j-t:=by omega
 have he' (i:ℕ):N-(t-j)-2*h*i=s.m*A+j-t-2*h*(r+i):=by simpa using he i
 simp_rw [he'] at eq
 rw[amP] at eq
 have hsplit:
   mr1 s A h r d c v q j =
   (∑a∈range g,(slots s.U (a*v)-slots s.U ((a+1)*v)) *
     (s.m*A+j-t-2*h*(r+a))) +
   slots s.U (g*v)*(s.m*A+j-t-2*h*(r+g)):=by
  unfold mr1
  rw[sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h:=mem_range.mp hi
    simp only[kept,ite_eq_left h.le,ite_eq_left (Nat.succ_le_of_lt h)]
    rfl
  · simp[kept,g,t]
 rw[hsplit]
 have hguard (W:ℕ):t-j≤W↔t≤W+j:=by omega
 simpa only[hguard] using eq
theorem mr9(s:Shape)(A h r d c v:ℕ)(hh:0<h)(hk:1≤131071-h)
  (hd:0<d):
  let N:=mr8 s A h r
  (∑W∈range N,fvB s h N W d c v)+aaK s A h r d c v =
   triangle s.U*lGd s (fun q j=>N+j-q*(131071-h)):=by
 dsimp only
 let N:=mr8 s A h r
 have hswap (F:ℕ→ℕ→ℕ→ℕ):
   (∑W∈range N,lGd s (F W)) =
    lGd s (fun q j=> ∑W∈range N,F W q j):=by
  unfold lGd
  rw[sum_comm]
  apply sum_congr rfl
  intro q _
  rw[sum_comm]
 simp_rw [msJ s h (mr8 s A h r) _ d c v hd]
 rw[hswap]
 simp only[aaK,lGd, ←sum_add_distrib,mul_sum]
 apply sum_congr rfl
 intro q _
 apply sum_congr rfl
 intro j hj
 exact mr3 s A h r d c v q j hh hk
  ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _))
theorem mr6{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (t:mnj)(hh:0<h)(hk:h≤131070)
  (hnodes:mnE t.shape=t.mnE)
  (hmoment:mo3 t.shape.B t.shape.J≤t.mnI)
  (small:t.shape.B<K1.p)(W:ℕ)
  (hW:dZW.l6z h t.shape W):
  dZW.l6y h t.shape W≤aDc h t +
   ∑w∈range (W+1),Module.finrank FX (l4p Crt word t.shape w):=by
 have hlocal:=mn2.dIQ mn3.proof mn4.proof
 have hvol:=mi0.mi3 (by omega:h≤131071) t.shape W hW
 have hcontact:=mi0.dXE h word t.shape W
 have hpole:=aCw hlocal hh (hk.trans_lt (by decide)) Crt word t.shape small W
 have hsum:=mn1.telescope hk Crt word t.shape W
 have hphys:dZW.l56 t.shape=triangle t.shape.U*t.mnE:=by
  rw[←hnodes]
  unfold dZW.l56 mnE
  rw[Nat.mul_assoc]
 rw[hphys] at hcontact
 have hextra:=Nat.mul_le_mul_left (2*h*(t.shape.U+1)) hmoment
 unfold aDc
 omega
def mrL(t:mnj)(A h r:ℕ):Prop:=
 t.shape.B*(131071-h)< mr8 t.shape A h r
theorem mr7{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (t:mnj)(A r d c v:ℕ)(hh:0<h)(hk:h≤131070)(hd:0<d)
  (hnodes:mnE t.shape=t.mnE)
  (hmoment:mo3 t.shape.B t.shape.J≤t.mnI)
  (small:t.shape.B<K1.p)(width:mrL t A h r)
  (bhu:aDc h t<aaK t.shape A h r d c v):
  let N:=mr8 t.shape A h r
  (∑W∈range N,fvB t.shape h N W d c v) <
   ∑W∈range N,Module.finrank FX (l4p Crt word t.shape W):=by
 dsimp only
 let N:=mr8 t.shape A h r
 have hw:t.shape.B*(131071-h)<N:=width
 have hcomplete:N-1+1=N:=by omega
 have hf:=mr6 Crt word t hh hk hnodes hmoment small (N-1) (by
  intro q hq j _
  rw[hcomplete]
  exact(Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
 unfold dZW.l6y at hf
 rw[hcomplete] at hf
 have ht:=mr9 t.shape A h r d c v hh (by omega) hd
 dsimp only at ht
 change (∑W∈range N,fvB t.shape h N W d c v)+aaK t.shape A h r d c v =
  triangle t.shape.U*lGd t.shape (fun q j=>N+j-q*(131071-h)) at ht
 change (∑W∈range N,fvB t.shape h N W d c v) <
  ∑W∈range N,Module.finrank FX (l4p Crt word t.shape W)
 omega
theorem msU{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (s:Shape)(N:ℕ)(abd:0 < ∑W∈range N,Module.finrank FX (l4p Crt word s W)):
  ∃P∈l4p Crt word s (N-1),P≠0:=by
 by_contra! hz
 have hall:(∑W∈range N,Module.finrank FX (l4p Crt word s W))=0:=by
  apply sum_eq_zero
  intro W hW
  have hW':W≤N-1:=by have:=mem_range.mp hW;omega
  have hb:l4p Crt word s W= ⊥ := by
   apply bot_unique
   intro P hP
   exact(Submodule.mem_bot FX).mpr
    (hz P (l4t Crt word rfl rfl rfl le_rfl hW' hP))
  rw[hb,finrank_bot]
 omega
theorem mr5{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (t:mnj)(A r d c v:ℕ)(hh:0<h)(hk:h≤131070)(hd:0<d)
  (hnodes:mnE t.shape=t.mnE)
  (hmoment:mo3 t.shape.B t.shape.J≤t.mnI)
  (small:t.shape.B<K1.p)(smallSeed:t.shape.U<K1.p)(width:mrL t A h r)
  (bhu:aDc h t<aaK t.shape A h r d c v)
  {G:Jet}(irr:Irreducible G)(seeded:lFd G)
  (slope:d≤G.natDegree)(seed:v≤a8L G)(agd:G.natDegree+c≤jetDegree G):
  ∃Q∈l4p Crt word t.shape (mr8 t.shape A h r-1), ¬ G∣Q:=by
 by_contra! shared
 let N:=mr8 t.shape A h r
 have abd:=mr7 Crt word t A r d c v hh hk hd hnodes hmoment small width bhu
 obtain⟨P,hP,hnP⟩:=msU Crt word t.shape N (lt_of_le_of_lt (Nat.zero_le _) abd)
 have hpc (j i:ℕ):((P.coeff j).coeff i).totalDegree≤t.shape.U:=by
  by_cases hz:((P.coeff j).coeff i)=0
  · simp[hz]
  · exact(l4u Crt word hP j i hz).2.2
 obtain⟨Q,hQ,hAvoid⟩:=mrI.mrN t.shape h N d c v hh
  (l4p Crt word t.shape) G P irr (hd.trans_le slope) seeded hnP (shared P hP)
  smallSeed hpc slope seed agd
  (fun _ _ _ hR=>l4u Crt word hR)
  (fun W _ R hR hnR=>mi0.mja hh hk Crt word t.shape W R hR hnR)
  (fun _ _ _ hR i a hshift=>l4t Crt word rfl rfl rfl le_rfl hshift
   (mi0.mi7 Crt word hR i a))
  abd
 exact hAvoid (shared Q hQ)
def mtq(s:Shape)(A h r q j i:ℕ):ℤ:=
 (s.m:ℤ)*A+j-(131071-(h:ℤ))*q-2*(h:ℤ)*(r+i)
theorem mtC(s:Shape)(A h r q j i:ℕ)(hk:h≤131071):
  ((s.m*A+j-q*(131071-h)-2*h*(r+i):ℕ):ℤ) =
   max 0 (mtq s A h r q j i):=by
 rw[Nat.sub_sub]
 have he:(↑(s.m*A+j:ℕ):ℤ)-(↑(q*(131071-h)+2*h*(r+i):ℕ):ℤ) =
   mtq s A h r q j i:=by
  simp only[mtq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hk]
  ring
 generalize s.m*A+j=x at *
 generalize q*(131071-h)+2*h*(r+i)=y at *
 by_cases hxy:y≤x
 · rw[Int.ofNat_sub hxy,he,max_eq_right (by omega)]
 · have hz:x-y=0:=Nat.sub_eq_zero_of_le (by omega)
   rw[hz,Int.ofNat_zero,max_eq_left (by omega)]
private theorem mtz(s:Shape)(A h r q j i c:ℕ)(hk:h+2≤131071):
  let f:=fun h=>((c*(s.m*A+j-q*(131071-h)-2*h*(r+i)):ℕ):ℤ)
  f (h+1)+f (h+1)≤f h+f (h+2):=by
 dsimp only
 simp only[Nat.cast_mul,mtC s A h r q j i (by omega),
  mtC s A (h+1) r q j i (by omega),mtC s A (h+2) r q j i hk, ←mul_add]
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg c)
 by_cases hn:mtq s A (h+1) r q j i≤0
 · rw[max_eq_left hn,zero_add]
   exact add_nonneg (le_max_left _ _) (le_max_left _ _)
 · rw[max_eq_right (le_of_not_ge hn)]
   have hlin:mtq s A (h+1) r q j i+mtq s A (h+1) r q j i =
     mtq s A h r q j i+mtq s A (h+2) r q j i:=by
    simp only[mtq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
   rw[hlin]
   exact add_le_add (le_max_right _ _) (le_max_right _ _)
def bhu(t:mnj)(A h r d c v:ℕ):ℤ:=
 (aaK t.shape A h r d c v:ℤ)-(aDc h t:ℤ)
theorem mtu(t:mnj)(A h r d c v:ℕ)(hk:h+2≤131071):
  bhu t A (h+1) r d c v+bhu t A (h+1) r d c v ≤
   bhu t A h r d c v+bhu t A (h+2) r d c v:=by
 have hg:(aaK t.shape A (h+1) r d c v:ℤ)+aaK t.shape A (h+1) r d c v ≤
   (aaK t.shape A h r d c v:ℤ)+aaK t.shape A (h+2) r d c v:=by
  simp only[aaK,lGd,mr1,Nat.cast_sum, ←sum_add_distrib]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  exact mtz t.shape A h r q j i _ hk
 have hd:(aDc (h+1) t:ℤ)+aDc (h+1) t=(aDc h t:ℤ)+aDc (h+2) t:=by
  simp only[aDc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 unfold bhu
 omega
theorem mtv(t:mnj)(A lo h r d c v:ℕ)(hl:lo≤h)(hk:h≤131070)
  (positive:0<bhu t A lo r d c v)
  (msA:bhu t A lo r d c v≤bhu t A (lo+1) r d c v):
  aDc h t<aaK t.shape A h r d c v:=by
 have inc:=mrg (f:=fun n=>bhu t A n r d c v)
  (fun n hn=>mtu t A n r d c v (by omega)) hl msA
 have hp:=positive.trans_le inc.1
 unfold bhu at hp
 omega
theorem mtB(t:mnj)(A lo h r:ℕ)(hl:lo≤h)(hk:h≤131071)
  (hs:2*r≤t.shape.B)(hw:mrL t A lo r):
  mrL t A h r:=by
 unfold mrL mr8 at *
 have hl':lo≤131071:=hl.trans hk
 have z:=Nat.mul_le_mul_left (h-lo) hs
 have hlip:t.shape.B*(131071-h)+2*h*r ≤
   t.shape.B*(131071-lo)+2*lo*r:=by
  have h₁:131071-h+(h-lo)=131071-lo:=by omega
  have h₂:lo+(h-lo)=h:=by omega
  have h₁':=congrArg (t.shape.B * ·) h₁
  have h₂':=congrArg (fun n:ℕ=>2*n*r) h₂
  simp only[Nat.mul_add,Nat.add_mul] at h₁' h₂'
  rw[Nat.mul_comm t.shape.B (h-lo)] at h₁'
  rw[Nat.mul_comm (2*(h-lo)) r, ←Nat.mul_assoc r 2 (h-lo),
   Nat.mul_comm r 2,Nat.mul_comm (2*r) (h-lo)] at h₂'
  omega
 omega
end fAU.mru
end Merged_R6960HelperSource
section Merged_R6960HelperSourceArithmetic
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace fAU.mru
open Finset
open a6C (Shape lGd slots)
open mnl (mnj aDc)
open mn8 (kept)
open mqV (mq6 mq8)
open mn6 (fCI moP)
open mqV (mri)
def mrV(base step bound cap:ℕ):ℕ:=
 let len:=mq6 base step bound cap
 len*bound-(len*base+step*(len*(len-1)/2))
theorem mrW(base step bound cap:ℕ):
  mrV base step bound cap= ∑a∈range cap,(bound-(base+step*a)):=by
 let len:=mq6 base step bound cap
 have hle:len≤cap:=by
  by_contra! bad
  exact(mq8 base step bound cap cap).mp bad |>.1.false
 rw[←sum_subset (range_mono hle) (f:=fun a=>bound-(base+step*a)) (by
  intro a ha hna
  apply Nat.sub_eq_zero_of_le
  have hn:=fun h=>hna (mem_range.mpr ((mq8 base step bound cap a).mpr
   ⟨mem_range.mp ha,h⟩))
  exact Nat.le_of_not_gt hn)]
 have hadd:(∑a∈range len,(bound-(base+step*a))) +
   (∑a∈range len,(base+step*a))=len*bound:=by
  rw[←sum_add_distrib]
  calc
   _= ∑_∈range len,bound:=by
    apply sum_congr rfl
    intro a ha
    exact Nat.sub_add_cancel ((mq8 base step bound cap a).mp (mem_range.mp ha)).2.le
   _=_:=by simp
 rw[sum_add_distrib, ←mul_sum,sum_const,card_range,nsmul_eq_mul,Finset.sum_range_id] at hadd
 change len*bound-(len*base+step*(len*(len-1)/2))=_
 exact(Nat.eq_sub_of_add_eq hadd).symm
private def mrR(s:Shape)(A h r d c v δ q j:ℕ):ℕ:=
 ∑i∈range (s.J/d+1),
  if j≤q∧(i+δ)*d≤j∧q+(i+δ)*c≤s.B then
   slots s.U ((i+δ)*v)*(s.m*A+j-q*(131071-h)-2*h*(r+i))
  else 0
private theorem mr2(s:Shape)(A h r d c v q j:ℕ)
  (hd:0<d)(hq:q≤s.B)(hjq:j≤q)(hj:j≤s.J):
  mr1 s A h r d c v q j+mrR s A h r d c v 1 q j =
   mrR s A h r d c v 0 q j:=by
 let K:=msV s d c q j
 let C:=kept s.U v K
 let w:=fun i=>s.m*A+j-q*(131071-h)-2*h*(r+i)
 have hphase (δ:ℕ):mrR s A h r d c v δ q j =
   ∑i∈range (s.J/d+1),C (i+δ)*w i:=by
  apply sum_congr rfl
  intro i _
  simp only[C,K,w,kept,msL s hd hq,hjq,true_and,ite_mul,zero_mul]
 have hmono:Antitone C:=by
  intro i l hi
  by_cases hl:l≤K
  · simp only[C,kept,ite_eq_left hl,ite_eq_left (hi.trans hl)]
    exact mri _ (Nat.mul_le_mul_right _ hi)
  · simp[C,kept,hl]
 have hK:K≤ s.J/d:=by
  have h:=((msL s hd hq).mp (le_rfl (a:=K))).1.trans hj
  exact(Nat.le_div_iff_mul_le hd).mpr h
 have hsum:mr1 s A h r d c v q j =
   ∑i∈range (s.J/d+1),(C i-C (i+1))*w i:=by
  apply sum_subset (range_mono (Nat.succ_le_succ hK))
  intro i _ hi
  have hi':¬ i≤K:=by
   intro h
   exact hi (mem_range.mpr (Nat.lt_succ_of_le h))
  have hi'':¬ i+1≤K:=by omega
  change (C i-C (i+1))*w i=0
  simp only[C,kept,ite_eq_right hi',ite_eq_right hi'',Nat.sub_self,Nat.zero_mul]
 rw[hsum,hphase 1,hphase 0, ←sum_add_distrib]
 apply sum_congr rfl
 intro i _
 rw[←Nat.add_mul,Nat.sub_add_cancel (hmono (Nat.le_succ i)),Nat.add_zero]
def column(s:Shape)(A h r c i δ j:ℕ):ℕ:=
 mrV (j*(131071-h)+2*h*(r+i)) (131071-h) (s.m*A+j)
  (s.B+1-(i+δ)*c-j)
theorem mrX(s:Shape)(A h r c i δ j:ℕ):
  column s A h r c i δ j =
   ∑q∈Ico j (s.B+1-(i+δ)*c),(s.m*A+j-q*(131071-h)-2*h*(r+i)):=by
 rw[column,mrW,sum_Ico_eq_sum_range]
 apply sum_congr rfl
 intro a _
 have h:=Nat.add_mul j a (131071-h)
 rw[Nat.sub_sub,h]
 congr 1
 ring
def ms8(s:Shape)(A h r d c v δ i:ℕ):ℕ:=
 slots s.U ((i+δ)*v) *
  fCI (fun a=>column s A h r c i δ ((i+δ)*d+a)) (s.J+1-(i+δ)*d)
def mrY(s:Shape)(A h r d c v δ:ℕ):ℕ:=
 fCI (ms8 s A h r d c v δ) (s.J/d+1)
private theorem mtt(s:Shape)(A h r d c v δ:ℕ):
  (∑q∈range (s.B+1), ∑j∈range (s.J+1),mrR s A h r d c v δ q j) =
   mrY s A h r d c v δ:=by
 unfold mrR mrY
 rw[moP]
 conv_lhs=>
  enter [2,q]
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 rw[sum_comm,ms8,moP, ←sum_Ico_eq_sum_range,mul_sum]
 have hfilter:(range (s.J+1)).filter ((i+δ)*d≤ ·)=Ico ((i+δ)*d) (s.J+1):=by
  ext j;simp[and_comm]
 rw[←hfilter,sum_filter]
 apply sum_congr rfl
 intro j _
 by_cases hj:(i+δ)*d≤j
 · rw[ite_eq_left hj,mrX,mul_sum]
   have hqfilter:
     (range (s.B+1)).filter (fun q=>j≤q∧q+(i+δ)*c≤s.B) =
      Ico j (s.B+1-(i+δ)*c):=by
    ext q
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   simp only[hj,true_and]
   rw[←sum_filter,hqfilter]
 · simp[hj]
theorem msy(s:Shape)(A h r d c v:ℕ)(hd:0<d):
  aaK s A h r d c v =
   mrY s A h r d c v 0-mrY s A h r d c v 1:=by
 have hbox (δ q:ℕ):
   (∑j∈range (s.J+1),mrR s A h r d c v δ q j) =
    ∑j∈range (min q s.J+1),mrR s A h r d c v δ q j:=by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
  intro j hj hnot
  have hn:¬ j≤q:=by
   simp only[mem_range,Nat.lt_succ_iff,le_min_iff] at hj hnot
   omega
  simp[mrR,hn]
 apply Nat.eq_sub_of_add_eq
 rw[←mtt, ←mtt]
 simp only[hbox,aaK,lGd, ←sum_add_distrib]
 apply sum_congr rfl
 intro q hq
 apply sum_congr rfl
 intro j hj
 have hj':=Nat.le_of_lt_succ (mem_range.mp hj)
 exact mr2 s A h r d c v q j hd (Nat.le_of_lt_succ (mem_range.mp hq))
  (hj'.trans (min_le_left _ _)) (hj'.trans (min_le_right _ _))
end fAU.mru
end Merged_R6960HelperSourceArithmetic
end Merged_R6960HelperSourceArithmetic
section Merged_HighCore82258ScheduleData
section Merged_HighCore82268JointRankBase
namespace mrx
open Finset
open dHs (dJB)
open mrB (kBv msc msM mty mrO)
theorem msv(L mu tau pivot:ℚ)(hL:0≤L)(hmu:0≤ mu)
  (htau:0≤tau)(htau':tau≤1){B J Bmax Jmax:ℕ}
  (hJB:J≤B)(hB:B≤Bmax)(hJ:J≤Jmax):
  let a:=mu+2*L*(B-1:ℕ)
  let v:=min a (L*(2*J-1:ℕ))
  ((((B-J:ℕ):ℚ)*v+J*a).ceil.toNat+B^2:ℕ) ≤
   ((4*L*Bmax*tau+mu-4*L*pivot)*J+(4*L*Jmax*(1-tau)+Bmax)*B+2*L*pivot^2+1:ℚ):=by
 dsimp only
 let a:=mu+2*L*(B-1:ℕ)
 let v:=min a (L*(2*J-1:ℕ))
 let q:ℚ:=((B-J:ℕ):ℚ)*v+J*a
 have ha:0≤a:=by dsimp[a];positivity
 have hv:0≤v:=le_min ha (by positivity)
 have hq:0≤q:=by dsimp[q];positivity
 have hb0:(0:ℚ)≤B:=Nat.cast_nonneg _
 have hj0:(0:ℚ)≤J:=Nat.cast_nonneg _
 have hb:(B:ℚ)≤Bmax:=by exact_mod_cast hB
 have hj:(J:ℚ)≤Jmax:=by exact_mod_cast hJ
 have hqceil:0≤q.ceil:=by
  have h:(0:ℚ)≤(q.ceil:ℚ):=hq.trans Rat.le_ceil
  exact_mod_cast h
 have hc:((q.ceil.toNat:ℕ):ℚ)≤q+1:=by
  rw[←Int.cast_natCast,Int.toNat_of_nonneg hqceil]
  exact Rat.ceil_lt.le
 have hva:v≤2*L*J:=by
  have hd:((2*J-1:ℕ):ℚ)≤2*J:=by exact_mod_cast Nat.sub_le (2*J) 1
  exact(min_le_right _ _).trans (by nlinarith only[mul_le_mul_of_nonneg_left hd hL])
 have haa:a≤ mu+2*L*B:=by
  have hd:((B-1:ℕ):ℚ)≤B:=by exact_mod_cast Nat.sub_le B 1
  dsimp[a]
  nlinarith only[mul_le_mul_of_nonneg_left hd hL]
 have hfirst:((B-J:ℕ):ℚ)*v≤((B:ℚ)-J)*(2*L*J):=by
  rw[Nat.cast_sub hJB]
  exact mul_le_mul_of_nonneg_left hva (sub_nonneg.mpr (by exact_mod_cast hJB))
 have hsecond:=mul_le_mul_of_nonneg_left haa hj0
 have hq':q≤4*L*B*J+mu*J-2*L*J^2:=by
  dsimp[q]
  linarith only[hfirst,hsecond]
 have hleft:=mul_le_mul_of_nonneg_left hb (show 0≤4*L*tau*J by positivity)
 have hright:=mul_le_mul_of_nonneg_left hj
  (show 0≤4*L*(1-tau)*B by positivity)
 have hsq:=mul_le_mul_of_nonneg_left hb hb0
 have htan: -2*L*(J:ℚ)^2≤ -4*L*pivot*J+2*L*pivot^2:=by
  nlinarith only[mul_nonneg hL (sq_nonneg ((J:ℚ)-pivot))]
 change ((q.ceil.toNat+B^2:ℕ):ℚ)≤_
 push_cast
 nlinarith only[hq',hc,hleft,hright,hsq,htan]
end mrx
end Merged_HighCore82268JointRankBase
section Merged_HighCore82258ScheduleData
set_option autoImplicit true
set_option maxRecDepth 18000
set_option autoImplicit true
set_option maxHeartbeats 2000000
section
namespace mrw
noncomputable section
open Polynomial
open a6C (Shape Jet Seeds FX lEB atX gbv lF7 lFz)
open dHs (dJB ODE lEV)
open lEQ (Active ajh lEI lEU lFx mass lF2 weight dot)
open lNt (lNC lND lNy lNz)
open scoped BigOperators Classical
export mrB (kBv msM msc ms3 mr4 ms4 mrH msa msD msC aDf running mty mrA)
end
end mrw
end
end Merged_HighCore82258ScheduleData
end Merged_HighCore82258ScheduleData
section Merged_HighCore82258PrefixProcess
section Merged_HighCore82258UpperGeometry
set_option autoImplicit true
section
set_option autoImplicit false
namespace mrv
noncomputable section
open P1 (K I node)
open a6C (FX Equation Seeds atX lFz dLt)
open dJT (Dx)
open Polynomial (eval₂RingHom)
abbrev lI2:=Polynomial Equation
instance msF:CommRing lI2:= @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
open scoped BigOperators
end
end mrv
end
end Merged_HighCore82258UpperGeometry
section Merged_HighCore82258PrefixProcess
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
namespace mrw
noncomputable section
open Polynomial
open mnV (aCN)
open a6C (Shape lEB Jet Equation gbv lF7 dLt)
open dHs (dJB lEV lFC toJet lFp CoordinateRing SeedField dJM dJN ODE)
open lEQ (Active dual lFU lEI lEU lFx lE5 lEF lF2 weight dot lFL lFM lGh lFk mass)
open lQd
open lNu
open lQd (lXr lWM)
open scoped BigOperators Classical
theorem msj{s:aCN}{P:Jet}
  (hb:s.free.shape.J≤ s.free.shape.B)(hc:s.agu.shape.J≤ s.agu.shape.B)
  (hP:lE5 P s.free.shape∨lE5 P s.agu.shape):lE5 P (aDf s):=by
 have ha:s.free.shape.B≤(aDf s).B:=
  (Nat.sub_add_cancel hb).symm.trans_le
   (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
 have hd:s.agu.shape.B≤(aDf s).B:=
  (Nat.sub_add_cancel hc).symm.trans_le
   (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
 intro j i h
 rcases hP with hp | hp
 · obtain⟨hg,hj,hu⟩:=hp j i h
   exact⟨hg.trans ha,hj.trans (le_max_left _ _),hu.trans (le_max_left _ _)⟩
 · obtain⟨hg,hj,hu⟩:=hp j i h
   exact⟨hg.trans hd,hj.trans (le_max_right _ _),hu.trans (le_max_right _ _)⟩
end
end mrw
end
end Merged_HighCore82258PrefixProcess
end Merged_HighCore82258PrefixProcess
end
