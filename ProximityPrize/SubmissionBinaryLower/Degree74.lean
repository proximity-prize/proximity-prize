import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JointMain67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.H74
open Polynomial ukp u3V
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation "φ" => (iterateFrobenius F[X] 2 6)
theorem resDiv {A B:F[X][X]} {q:F[X]} {a b s:ℕ} (hs:s<=a+b)
 (ha:∀j,j<s→q∣A.coeff j) (hb:∀j,j<s→q∣B.coeff j):
 q^s∣resultant A B a b:=by
 let w:ℕ->F[X]:=fun j=>if j<s then q else 1
 have pw:(∏j:Fin (a+b), w j.val)=q^s:=by
  rw[Fin.prod_univ_eq_prod_range w]
  have su:Finset.range s⊆Finset.range (a+b):=Finset.range_mono hs
  rw[<-Finset.prod_subset su (f:=w) (by intro i _ hi;exact if_neg (mt Finset.mem_range.mpr hi))]
  rw[Finset.prod_congr (rfl:Finset.range s=_) (g:=fun _=>q) (by intro i hi;exact if_pos (Finset.mem_range.mp hi))]
  simp
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 rw[<-pw,<-Equiv.prod_comp σ (fun i=>w i.val)]
 apply Finset.prod_dvd_prod_of_dvd
 intro i _
 dsimp [w]
 split
 .rename_i h
  induction i using Fin.addCases <;> simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
   split <;> first | exact dvd_zero _ | exact ha _ (lt_of_le_of_lt (Nat.sub_le _ _) h) | exact hb _ (lt_of_le_of_lt (Nat.sub_le _ _) h)
 exact one_dvd _
theorem shiftDiv {A:F[X][X]} {l:F[X]} {s:ℕ} {x w:F} (lw:w^64=l.eval x)
 (dl:(derivative l).eval x≠0)
 (div:(Polynomial.X-C x)^s∣eval₂ φ l A):
 ∀ j,j<s->j<64->Polynomial.X-C x∣(taylor (C w) A).coeff j:=by
 let q:=Polynomial.X-C x
 have qn:q≠0:=X_sub_C_ne_zero x
 obtain ⟨r,hr⟩:=dvd_iff_isRoot.mpr (show IsRoot (l-C (l.eval x)) x by simp [IsRoot])
 have rn:r.eval x≠0:=by
  have hh:=congrArg (fun p:F[X]=> (derivative p).eval x) hr
  simp [derivative_mul] at hh
  exact hh ▸ dl
 let P:=taylor (C w) A
 have ee:eval₂ φ (q*r) P=eval₂ φ l A:=by
  unfold P q
  rw[taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,<-hr]
  rw[iterateFrobenius_def, show (2:ℕ)^6=64 by decide]
  rw[<-map_pow,lw,sub_add_cancel]
 rw[<-ee] at div
 intro j
 induction j using Nat.strong_induction_on with
 | ind j ih =>
  intro js j64
  by_cases jd:P.natDegree<j
  .change q∣P.coeff j;rw[coeff_eq_zero_of_natDegree_lt jd];exact dvd_zero _
  let z:ℕ->F[X]:=fun i=>(P.coeff i)^64*(q*r)^i
  have dv:q^(j+1)∣∑i∈Finset.range (P.natDegree+1), z i:=by
   rw[eval₂_eq_sum_range] at div
   simp only[iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at div
   exact dvd_trans (pow_dvd_pow q js) div
  have sub:q^(j+1)∣∑i∈(Finset.range (P.natDegree+1)).erase j, z i:=by
   apply Finset.dvd_sum
   intro i hi
   rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with ij|ij
   .exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow q j64) (pow_dvd_pow_of_dvd (ih i ij (by omega) (by omega)) 64)) _
   exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow q ij) (pow_dvd_pow_of_dvd (dvd_mul_right q r) i)) _
  rw[<-Finset.add_sum_erase _ z (Finset.mem_range.mpr (show j<P.natDegree+1 by omega))] at dv
  have d:q^j*q∣q^j*((P.coeff j)^64*r^j):=by
   rw[<-pow_succ,mul_left_comm,<-mul_pow]
   exact (dvd_add_left sub).mp dv
  have ex:=dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left (pow_ne_zero j qn)).mp d)
  change (((P.coeff j)^64*r^j).eval x)=0 at ex
  rw[eval_mul,eval_pow,eval_pow] at ex
  exact dvd_iff_isRoot.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ex).resolve_right (pow_ne_zero j rn)))
theorem shiftAll {A:F[X][X]} {q w:F[X]} (h:∀ j,j<=A.natDegree→q∣(taylor w A).coeff j):
 C q∣A:=by
 have dv:C q∣taylor w A:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  by_cases ij:i<=A.natDegree
  .exact h i ij
  rw[coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor];omega)]
  exact dvd_zero _
 obtain ⟨P,hP⟩:=dv
 have ht:=congrArg (taylor (-w)) hP
 rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 exact ⟨_,ht⟩
theorem height [PerfectRing F 2] [IsAlgClosed F] {A B:F[X][X]} {M l:F[X]} {m:ℕ}
 (an:A≠0) (bn:B≠0) (co:IsRelPrime A B)
 (da:A.natDegree<=7) (db:B.natDegree<=7)
 (ha:wdegBi 0 A<=m) (hb:wdegBi 0 B<=m)
 {z:F} (ln:derivative l=C z) (zn:z≠0)
 (mn:M≠0) (ma:M∣eval₂ φ l A) (mb:M∣eval₂ φ l B):
 M.natDegree<=(A.natDegree+B.natDegree)*m:=by
 let R:=resultant A B A.natDegree B.natDegree
 have rn:R≠0:=by
  apply u8Z A B an bn
  intro q ha hb
  have qn:q≠0:=by
   rintro rfl
   exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective F[X] (RatFunc F))).mpr an (zero_dvd_iff.mp ha)
  obtain ⟨g,gp,gn,gd,ga⟩:=u4M q qn
  have gu:=co (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans ha))
    (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans hb))
  exact ga.isUnit (gu.map (Polynomial.mapRingHom _))
 have dv:M∣R:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,le_rootMultiplicity_iff rn]
  let s:=M.rootMultiplicity x
  let w:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
  have lw:w^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
  have dl:(derivative l).eval x≠0:=by rw[ln,eval_C];exact zn
  have sub:(Polynomial.X-C x)^s∣M:=(le_rootMultiplicity_iff mn).mp le_rfl
  have ac:=shiftDiv lw dl (sub.trans ma)
  have bc:=shiftDiv lw dl (sub.trans mb)
  have le:s<=A.natDegree+B.natDegree:=by
   by_contra! bad
   have ca:C (Polynomial.X-C x)∣A:=shiftAll (w:=C w) (fun j hj=>ac j (by omega) (by omega))
   have cb:C (Polynomial.X-C x)∣B:=shiftAll (w:=C w) (fun j hj=>bc j (by omega) (by omega))
   exact not_isUnit_X_sub_C x (isUnit_C.mp (co ca cb))
  unfold R
  rw[<-resultant_taylor A B (C w),natDegree_taylor,natDegree_taylor]
  exact resDiv le (fun i hi=>ac i hi (by omega)) (fun i hi=>bc i hi (by omega))
 have q:=urX 0 m m A.natDegree B.natDegree A B ha hb le_rfl le_rfl
 apply (natDegree_le_of_dvd dv rn).trans
 apply q.trans
 rw[add_mul]; omega
open ucw A67
def b8:List BF64:=[elt 3828924929920761374,elt 14240721500561113477,elt 9303739968813286176,elt 11700075222122209744]
def b4:List BF64:=[elt 4655007602207476566,elt 1603506920077662988,elt 17550820911784269750]
def b0:List BF64:=[elt 3839293728860960712,elt 17358731968553776273,elt 10450024245662253588]
private theorem id8:ucw.sq rowT=plus (plus b8 (ucw.scale (elt 837147975862317341) ueg)) (ucw.scale (elt 12973227672321369620) rowT):=by decide +kernel
private theorem id4:rowY=plus (plus (plus (ucw.scale (elt 9966186532851526947) ueg) (ucw.scale (elt 13452271917889840253) rowT)) (ucw.scale (elt 11613306016430400812) b8)) b4:=by decide +kernel
private theorem id0:ucw.sq b8=plus (plus (ucw.scale (elt 3018771121568044343) rowT) (ucw.scale (elt 18205988264116003611) b8)) b0:=by decide +kernel
structure Basis (l y:F[X]) where
 t:F[X]
 z:F[X]
 r:F[X]
 u:F[X]
 q:F[X]
 β:F
 a:F
 b:F
 c:F
 d:F
 e:F
 f:F
 g:F
 dl:l.natDegree=32
 dt:t.natDegree=16
 dz:z.natDegree=8
 dr:r.natDegree=4
 du:u.natDegree<=4
 dq:q.natDegree<=1
 low:l^2=t+C β*l+q^64
 mid:t^2=z+C a*l+C b*t
 top:z^2=C c*t+C d*z+u
 high:y=C e*l+C f*t+C g*z+r
def basis (η:BF64 →+* F):Basis (linear η ueg) (linear η rowY) where
 t:=linear η rowT
 z:=linear η b8
 r:=linear η b4
 u:=linear η b0
 q:=linear η [elt 3219054769039023589]
 β:=η (elt 10555525045555184428)
 a:=η (elt 837147975862317341)
 b:=η (elt 12973227672321369620)
 c:=η (elt 3018771121568044343)
 d:=η (elt 18205988264116003611)
 e:=η (elt 9966186532851526947)
 f:=η (elt 13452271917889840253)
 g:=η (elt 11613306016430400812)
 dl:=(unt η).dl
 dt:=(unt η).dt
 dz:=udv η b8 3 (by decide) (by decide +kernel)
 dr:=udv η b4 2 (by decide) (by decide +kernel)
 du:=ujC η _ 2 (by decide)
 dq:=ujC η _ 0 (by decide)
 low:=(unt η).low
 mid:=by unfold linear;rw[<-lsq,id8,lplus,lplus,lscale,lscale];rfl
 top:=by unfold linear;rw[<-lsq,id0,lplus,lplus,lscale,lscale];rfl
 high:=by
  unfold linear
  conv => lhs;rw[id4,lplus,lplus,lplus,lscale,lscale,lscale]
  rfl
variable {l y:F[X]}
def Span (l:F[X]) (n:ℕ) (p:F[X]):Prop:=∃A:F[X][X], A.natDegree<=n /\ eval₂ φ l A=p
namespace Span
variable {m n:ℕ} {p q:F[X]}
theorem add (a:Span l m p) (b:Span l n q):Span l (max m n) (p+q):=by
 obtain ⟨A,da,rfl⟩:=a;obtain ⟨B,db,rfl⟩:=b
 exact ⟨A+B,(natDegree_add_le _ _).trans (max_le_max da db),eval₂_add _ _⟩
theorem mul (a:Span l m p) (b:Span l n q):Span l (m+n) (p*q):=by
 obtain ⟨A,da,rfl⟩:=a;obtain ⟨B,db,rfl⟩:=b
 exact ⟨A*B,natDegree_mul_le.trans (Nat.add_le_add da db),eval₂_mul _ _⟩
theorem inc (a:Span l m p) (h:m<=n):Span l n p:=by
 obtain ⟨A,da,rfl⟩:=a;exact ⟨A,da.trans h,rfl⟩
theorem block (l p:F[X]):Span l 0 (p^64):=by
 refine ⟨C p,by simp,?_⟩;rw[eval₂_C,iterateFrobenius_def];rfl
theorem sc [PerfectRing F 2] (a:Span l m p) (k:F):Span l m (C k*p):=by
 let z:=((frobeniusEquiv F 2).symm^[6]) k
 have dz:z^64=k:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 k 6
 have b:= (block l (C z)).mul a
 rwa[<-map_pow,dz,zero_add] at b
theorem lx (l:F[X]):Span l 1 l:=⟨Polynomial.X,by simp,eval₂_X _ _⟩
end Span
theorem wsub {A B:F[X][X]} {m k:ℕ} (a:wdegBiDom k A<=m) (b:wdegBiDom k B<=m):
 wdegBiDom k (A-B)<=m:=by
 rw[urH] at *
 intro j i h
 rw[coeff_sub,coeff_sub] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,sub_self]))
 exact a j i v
theorem wadd {A B:F[X][X]} {m k:ℕ} (a:wdegBiDom k A<=m) (b:wdegBiDom k B<=m):
 wdegBiDom k (A+B)<=m:=by
 rw[urH] at *
 intro j i h
 rw[coeff_add,coeff_add] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,zero_add]))
 exact a j i v
def Wt (m:ℕ) (P:F[X][X]):Prop:=∀j i,(P.coeff j).coeff i≠0->64*i+32*j<=m
namespace Wt
variable {A B:F[X][X]} {m n:ℕ}
theorem inc (a:Wt m A) (h:m<=n):Wt n A:=fun j i hi=>(a j i hi).trans h
theorem add (a:Wt m A) (b:Wt m B):Wt m (A+B):=by
 intro j i h
 rw[coeff_add,coeff_add] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,zero_add]))
 exact a j i v
theorem sub (a:Wt m A) (b:Wt m B):Wt m (A-B):=by
 intro j i h
 rw[coeff_sub,coeff_sub] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,sub_self]))
 exact a j i v
theorem mul (a:Wt m A) (b:Wt n B):Wt (m+n) (A*B):=by
 intro j i h
 rw[coeff_mul,finsetSum_coeff] at h
 obtain ⟨⟨u,v⟩,uv,d⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 rw[coeff_mul] at d
 obtain ⟨⟨r,t⟩,rt,g⟩:=Finset.exists_ne_zero_of_sum_ne_zero d
 have e:u+v=j:=Finset.mem_antidiagonal.mp uv
 have f:r+t=i:=Finset.mem_antidiagonal.mp rt
 have k:=a u r (left_ne_zero_of_mul g)
 have z:=b v t (right_ne_zero_of_mul g)
 omega
theorem cons (p:F[X]):Wt (64*p.natDegree) (C p):=by
 intro j i h
 by_cases u:j=0
 .subst j;rw[coeff_C_zero] at h
  have:=le_natDegree_of_ne_zero h;omega
 simp [coeff_C,u] at h
theorem coeff (a:Wt m A) {j:ℕ} (h:A.coeff j≠0):64*(A.coeff j).natDegree+32*j<=m:=
 a j _ (leadingCoeff_ne_zero.mpr h)
end Wt
def Slot (l:F[X]) (m:ℕ) (p:F[X]):Prop:=
 ∃A:F[X][X], Monic A /\ A.natDegree=m /\ Wt (32*m) A /\ eval₂ φ l A=p
namespace Slot
variable {m n:ℕ} {p q:F[X]}
theorem span (a:Slot l m p):Span l m p:=by
 obtain ⟨A,_,da,_,rfl⟩:=a;exact ⟨A,da.le,rfl⟩
theorem mul (a:Slot l m p) (b:Slot l n q):Slot l (m+n) (p*q):=by
 obtain ⟨A,ma,da,wa,rfl⟩:=a;obtain ⟨B,mb,db,wb,rfl⟩:=b
 refine ⟨A*B,ma.mul mb,by rw[natDegree_mul ma.ne_zero mb.ne_zero,da,db],?_,eval₂_mul _ _⟩
 exact (wa.mul wb).inc (by omega)
theorem trim (a:Slot l m p) {B:F[X][X]} (db:B.natDegree<m) (wb:Wt (32*m) B):
 Slot l m (p-eval₂ φ l B):=by
 obtain ⟨A,ma,da,wa,rfl⟩:=a
 rw[<-da] at db
 exact ⟨A-B,ma.sub_of_left (degree_lt_degree db),by rw[natDegree_sub_eq_left_of_natDegree_lt db,da],
  wa.sub wb,eval₂_sub _⟩
theorem bump [PerfectRing F 2] (a:Slot l m p) (b:Slot l n q) (lt:n<m) (k:F):
 Slot l m (p-C k*q):=by
 let z:=((frobeniusEquiv F 2).symm^[6]) k
 have dz:z^64=k:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 k 6
 obtain ⟨B,mb,db,wb,rfl⟩:=b
 by_cases ck:z=0
 .rw[ck,zero_pow (by decide)] at dz;rw[<-dz,map_zero,zero_mul,sub_zero];exact a
 have cn:C (C z)≠(0:F[X][X]):=C_ne_zero.mpr (C_ne_zero.mpr ck)
 have h:=a.trim (B:=C (C z)*B) (by rw[natDegree_mul cn mb.ne_zero,natDegree_C,db];omega)
   (((Wt.cons (C z)).mul wb).inc (by rw[natDegree_C];omega))
 rwa[eval₂_mul,eval₂_C,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-map_pow,dz] at h
theorem lx (l:F[X]):Slot l 1 l:=by
 refine ⟨Polynomial.X,monic_X,natDegree_X,?_,eval₂_X _ _⟩
 intro j i h
 simp only[coeff_X] at h;split at h
 .rename_i hj;subst j;have:=le_natDegree_of_ne_zero h;rw[natDegree_one] at this;omega
 simp at h
theorem unit (l:F[X]):Slot l 0 1:=by
 refine ⟨1,monic_one,natDegree_one,?_,eval₂_one _ _⟩
 rw[<-map_one (C:F[X] →+* F[X][X])];exact (Wt.cons 1).inc (by simp)
end Slot
variable [PerfectRing F 2]
namespace Basis
variable (s:Basis l y)
include s
theorem ts:Slot l 2 s.t:=by
 have h:=((Slot.lx l).mul (Slot.lx l)).bump (Slot.lx l) (by decide) s.β
 have hh:=h.trim (B:=C s.q) (by rw[natDegree_C];decide) ((Wt.cons s.q).inc (by have:=s.dq;omega))
 rw[eval₂_C,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-pow_two,s.low] at hh
 convert hh using 1
 ring
theorem zs:Slot l 4 s.z:=by
 have h:=((s.ts.mul s.ts).bump s.ts (by decide) s.b).bump (Slot.lx l) (by decide) s.a
 rw[<-pow_two,s.mid,add_sub_cancel_right,add_sub_cancel_right] at h
 exact h
end Basis
def Cut (l:F[X]) (m:ℕ) (p:F[X]):Prop:=∃a b,Span l 7 a /\ b.natDegree<=m /\ p=a+b
namespace Cut
variable {p q:F[X]} {m n:ℕ}
theorem easy (a:Span l n p) (le:n<=7):Cut l m p:=
 ⟨_,0,a.inc le,by simp,by simp⟩
theorem add (a:Cut l m p) (b:Cut l m q):Cut l m (p+q):=by
 obtain ⟨u,v,hu,hv,rfl⟩:=a;obtain ⟨r,t,hr,ht,rfl⟩:=b
 exact ⟨u+r,v+t,(hu.add hr).inc le_rfl,(natDegree_add_le _ _).trans (max_le hv ht),by ring⟩
theorem sc (a:Cut l m p) (k:F):Cut l m (C k*p):=by
 obtain ⟨u,v,hu,hv,rfl⟩:=a
 exact ⟨_,_,hu.sc k,(natDegree_C_mul_le k v).trans hv,mul_add ..⟩
theorem block (a:Cut l m p) (r:F[X]) {d:ℕ} (le:64*r.natDegree+m<=d):Cut l d (r^64*p):=by
 obtain ⟨u,v,hu,hv,rfl⟩:=a
 refine ⟨_,r^64*v,((Span.block l r).mul hu).inc (by decide),natDegree_mul_le.trans ?_,mul_add ..⟩
 rw[natDegree_pow];omega
end Cut
def idx (i:ℕ):ℕ:=i%2*32+i/2%2*16+i/4%2*8
theorem idx_inj {i j:ℕ} (a:i<=7) (b:j<=7) (d:idx i=idx j):i=j:=by interval_cases i <;> interval_cases j <;> norm_num [idx] at *
theorem idx_small {i:ℕ} (a:i<=7):idx i<64:=by unfold idx;omega
namespace Basis
variable (s:Basis l y)
include s
theorem zz {p:F[X]} {m d:ℕ} (hp:Span l m p) (md:m<=3) (pd:4+p.natDegree<=d):
 Cut l d (s.z*(p*s.z)):=by
 refine ⟨_,s.u*p,((((s.ts.span.sc s.c).add (s.zs.span.sc s.d)).mul hp).inc (by omega)),
  natDegree_mul_le.trans ((Nat.add_le_add_right s.du _).trans pd),?_⟩
 linear_combination p*s.top
theorem ttZ:∃P, Span l 6 P /\ s.t*(s.t*s.z)=P+s.u:=by
 refine ⟨_,(((s.ts.span.sc s.c).add (s.zs.span.sc s.d)).add
    ((((Span.lx l).sc s.a).add (s.ts.span.sc s.b)).mul s.zs.span)).inc (by decide),?_⟩
 linear_combination s.z*s.mid+s.top
theorem llZ:Cut l 56 (l*((l*s.t)*s.z)):=by
 obtain ⟨P,hp,ee⟩:=s.ttZ
 refine ⟨_,s.u,(hp.add (((((Span.lx l).sc s.β).add (Span.block l s.q)).mul
  s.ts.span).mul s.zs.span)).inc (by decide), s.du.trans (by decide),?_⟩
 linear_combination (s.t*s.z)*s.low+ee
theorem txZ:Cut l 56 (s.t*((l*s.t)*s.z)):=by
 obtain ⟨P,hp,ee⟩:=s.ttZ
 refine ⟨_,l*s.u,((Span.lx l).mul hp).inc le_rfl,natDegree_mul_le.trans ?_,?_⟩
 .rw[s.dl];have:=s.du;omega
 linear_combination l*ee
theorem combine {p:F[X]} {m:ℕ} (a:Cut l m (l*p)) (b:Cut l m (s.t*p)) (c:Cut l m (s.z*p)):
 Cut l m ((y-s.r)*p):=by
 have eq:=congrArg (fun t=>t-s.r) s.high
 rw[add_sub_cancel_right] at eq
 rw[eq,add_mul,add_mul,mul_assoc,mul_assoc (C s.f),mul_assoc (C s.g)]
 exact ((a.sc s.e).add (b.sc s.f)).add (c.sc s.g)
theorem coord (i:ℕ) (hi:i<=7):
 ∃p, Slot l i p /\ p≠0 /\ p.natDegree=idx i /\ Cut l (idx i) ((y-s.r)*p):=by
 have dn {p:F[X]} {i:ℕ} (h:p.natDegree=i) (u:0 < i):p≠0:=by intro e;rw[e,natDegree_zero] at h;omega
 have ln:=dn s.dl (by decide)
 have tn:=dn s.dt (by decide)
 have zn:=dn s.dz (by decide)
 have ht:=s.ts
 have hz:=s.zs
 have hx:=Slot.lx l
 have hu:=Slot.unit l
 interval_cases i
 .have he:=hu
  refine ⟨_,he,one_ne_zero,by simp only [natDegree_one];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (hx.span.mul he.span) (by decide)
  .exact Cut.easy (ht.span.mul he.span) (by decide)
  .exact Cut.easy (hz.span.mul he.span) (by decide)
 .have he:=hx
  refine ⟨_,he,ln,by rw[s.dl];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (hx.span.mul he.span) (by decide)
  .exact Cut.easy (ht.span.mul he.span) (by decide)
  .exact Cut.easy (hz.span.mul he.span) (by decide)
 .have he:=ht
  refine ⟨_,he,tn,by rw[s.dt];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (hx.span.mul he.span) (by decide)
  .exact Cut.easy (ht.span.mul he.span) (by decide)
  .exact Cut.easy (hz.span.mul he.span) (by decide)
 .have he:=(hx.mul ht)
  refine ⟨_,he,(mul_ne_zero ln tn),by rw[natDegree_mul ln tn, s.dl, s.dt];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (hx.span.mul he.span) (by decide)
  .exact Cut.easy (ht.span.mul he.span) (by decide)
  .exact Cut.easy (hz.span.mul he.span) (by decide)
 .have he:=hz
  refine ⟨_,he,zn,by rw[s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (hx.span.mul he.span) (by decide)
  .exact Cut.easy (ht.span.mul he.span) (by decide)
  .simpa only[one_mul] using s.zz (d:=idx 4) hu.span (by decide) (by rw[natDegree_one];decide)
 .have he:=(hx.mul hz)
  refine ⟨_,he,(mul_ne_zero ln zn),by rw[natDegree_mul ln zn, s.dl, s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (hx.span.mul he.span) (by decide)
  .exact Cut.easy (ht.span.mul he.span) (by decide)
  .exact s.zz (d:=idx 5) hx.span (by decide) (by rw[s.dl];decide)
 .have he:=(ht.mul hz)
  refine ⟨_,he,(mul_ne_zero tn zn),by rw[natDegree_mul tn zn, s.dt, s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (hx.span.mul he.span) (by decide)
  .obtain ⟨P,hp,ee⟩:=s.ttZ;exact ⟨_,_,hp.inc (by decide),s.du.trans (by decide),ee⟩
  .exact s.zz (d:=idx 6) ht.span (by decide) (by rw[s.dt];decide)
 .have he:=((hx.mul ht).mul hz)
  refine ⟨_,he,(mul_ne_zero (mul_ne_zero ln tn) zn),by rw[natDegree_mul (mul_ne_zero ln tn) zn, natDegree_mul ln tn, s.dl, s.dt, s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact s.llZ
  .exact s.txZ
  .exact s.zz (d:=idx 7) (hx.mul ht).span (by decide) (by rw[natDegree_mul ln tn,s.dl,s.dt];decide)
end Basis
namespace Basis
variable (s:Basis l y)
include s
theorem slots {A:F[X][X]} (an:A≠0) (cap:A.natDegree<=7):
 let n:=eval₂ φ l A
 n≠0 /\ (∃i≤A.natDegree,n.natDegree%64=idx i) /\
 Wt (n.natDegree+32*A.natDegree) A /\
 Cut l n.natDegree ((y-s.r)*n):=by
 generalize h:A.natDegree=v at cap ⊢
 induction v using Nat.strong_induction_on generalizing A with
 | ind v ih =>
  intro n
  obtain ⟨p,⟨P,mp,dp,wp,ep⟩,pn,pd,cp⟩:=s.coord v cap
  let c:=A.leadingCoeff
  have cn:c≠0:=leadingCoeff_ne_zero.mpr an
  let Q:=C c*P
  let R:=A-Q
  let w:=c^64*p
  have wn:w≠0:=mul_ne_zero (pow_ne_zero _ cn) pn
  have dw:w.natDegree=64*c.natDegree+idx v:=by
   unfold w;rw[natDegree_mul (pow_ne_zero _ cn) pn,natDegree_pow,pd]
  have wr:w.natDegree%64=idx v:=by rw[dw];have:=idx_small cap;omega
  have qn:Q≠0:=mul_ne_zero (C_ne_zero.mpr cn) mp.ne_zero
  have dq:Q.natDegree=v:=by
   unfold Q;rw[natDegree_mul (C_ne_zero.mpr cn) mp.ne_zero,natDegree_C,dp,zero_add]
  have qw:Wt (w.natDegree+32*v) Q:=by
   exact ((Wt.cons c).mul wp).inc (by omega)
  have we:eval₂ φ l Q=w:=by
   unfold Q;rw[eval₂_mul,ep,eval₂_C,iterateFrobenius_def];rfl
  have eq:A=R+Q:=(sub_add_cancel A Q).symm
  have wc:Cut l w.natDegree ((y-s.r)*w):=by
   unfold w at *
   rw[mul_left_comm]
   exact cp.block c dw.ge
  by_cases r:R=0
  .have e:A=Q:=by rw[r,zero_add] at eq;exact eq
   unfold n;rw[e,we]
   exact ⟨wn,⟨v,le_rfl,wr⟩,qw,wc⟩
  have dr:R.natDegree<v:=by
   rw[<-h]
   apply natDegree_lt_natDegree r
   apply degree_sub_lt_left _ an
   .unfold Q;rw[leadingCoeff_mul,leadingCoeff_C,mp.leadingCoeff,mul_one]
   rw[degree_eq_natDegree an,degree_eq_natDegree qn,h,dq]
  let t:=eval₂ φ l R
  obtain ⟨tn,⟨i,iv,ri⟩,tw,tc⟩:=ih _ dr r rfl (by omega)
  have nt:n=t+w:=by unfold n;rw[eq,eval₂_add,we]
  have ne:t.natDegree≠w.natDegree:=by
   intro d
   have u:idx i=idx v:=ri.symm.trans ((congrArg (·%64) d).trans wr)
   have eqi:=idx_inj (iv.trans (dr.le.trans cap)) cap u
   omega
  have nd:n.natDegree=max t.natDegree w.natDegree:=by rw[nt,dom67 ne]
  have n0:n≠0:=by intro z;rw[z,natDegree_zero] at nd;omega
  refine ⟨n0,?_,?_,?_⟩
  .obtain le|le:=le_total t.natDegree w.natDegree
   .exact ⟨v,le_rfl,by rw[nd,max_eq_right le,wr]⟩
   exact ⟨i,iv.trans dr.le,by rw[nd,max_eq_left le];exact ri⟩
  .change Wt (t.natDegree+32*R.natDegree) R at tw
   rw[eq];exact (tw.inc (by omega)).add (qw.inc (by omega))
  have grow {j:ℕ} {a:F[X]} (c:Cut l j a) (le:j<=n.natDegree):Cut l n.natDegree a:=by
   obtain ⟨u,b,hu,hb,eq⟩:=c
   exact ⟨u,b,hu,hb.trans le,eq⟩
  have cj:= (grow tc (show t.natDegree<=n.natDegree by omega)).add (grow wc (by omega))
  rw[<-mul_add,<-nt] at cj
  exact cj
end Basis
namespace Basis
variable (s:Basis l y)
include s
theorem residue {p:F[X]} (h:Span l 7 p):p.natDegree%8=0:=by
 obtain ⟨A,ha,rfl⟩:=h
 by_cases an:A=0
 .simp[an]
 obtain ⟨i,iv,ri⟩:=(s.slots an ha).2.1
 unfold idx at ri
 omega
theorem jump {A B:F[X][X]} {p e:F[X]} (an:A≠0) (da:A.natDegree<=7) (db:B.natDegree<=7)
 (en:e≠0) (eq:p*eval₂ φ l A=e*(y*eval₂ φ l A+eval₂ φ l B)):
 e.natDegree+4=p.natDegree \/ ∃i:ℕ,1 <= i /\ e.natDegree+8*i=p.natDegree:=by
 let n:=eval₂ φ l A
 let t:=eval₂ φ l B
 have hn:Span l 7 n:=⟨_,da,rfl⟩
 have ht:Span l 7 t:=⟨_,db,rfl⟩
 obtain ⟨nn,_,_,U,V,hu,hv,rel⟩:=s.slots an da
 change (y-s.r)*n=U+V at rel
 have dn:=s.residue hn
 have dm:=s.residue (hu.add ht)
 have rn:s.r≠0:=by intro z;have:=s.dr;rw[z,natDegree_zero] at this;omega
 have dv:(s.r*n+V).natDegree=4+n.natDegree:=by
  have dd:(s.r*n).natDegree=4+n.natDegree:=by rw[natDegree_mul rn nn,s.dr]
  change V.natDegree<=n.natDegree at hv
  rw[natDegree_add_eq_left_of_natDegree_lt (show V.natDegree<(s.r*n).natDegree by omega),dd]
 have sum:y*n+t=s.r*n+V+(U+t):=by linear_combination rel
 have de:(y*n+t).natDegree=max (4+n.natDegree) (U+t).natDegree:=by
  rw[sum,dom67 (by omega),dv]
 have ne:y*n+t≠0:=by intro z;rw[z,natDegree_zero] at de;omega
 change p*n=e*(y*n+t) at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en ne)
 have d:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en ne] at d
 by_cases small:e.natDegree+4=p.natDegree
 .exact Or.inl small
 have hi:4+n.natDegree<=(U+t).natDegree:=by
  by_contra! bad
  rw[de,max_eq_left bad.le] at d
  exact small (Nat.add_right_cancel (show e.natDegree+4+n.natDegree=p.natDegree+n.natDegree by rw[add_assoc];exact d.symm))
 rw[de,max_eq_right hi] at d
 obtain ⟨a,ha⟩:=Nat.dvd_of_mod_eq_zero dn
 obtain ⟨b,hb⟩:=Nat.dvd_of_mod_eq_zero dm
 have ha':n.natDegree=8*a:=ha
 have hb':(U+t).natDegree=8*b:=hb
 rw[ha',hb'] at d hi
 have ab:a<=b:=by omega
 obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le ab
 rw[e,Nat.mul_add] at d hi
 exact Or.inr ⟨k,by omega,by omega⟩
end Basis
local notation "ι" => (algebraMap F[X] (RatFunc F))
def form (A:F[X][X]) (p e:F[X]) (j:ℕ):F[X]:=
 A.coeff j*p^j*e^(A.natDegree-j)
def hom (A:F[X][X]) (p e:F[X]):F[X]:=
 ∑j∈Finset.range (A.natDegree+1),form A p e j
theorem hom_eq (A:F[X][X]) {p e:F[X]} (en:e≠0):
 ι (hom A p e)=eval₂ ι (ι p/ι e) A*ι e^A.natDegree:=by
 have en':ι e≠0:=fun z=>en ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 unfold hom form
 rw[map_sum,eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j hj
 have jn:j<=A.natDegree:=by simpa using Finset.mem_range.mp hj
 rw[map_mul,map_mul,map_pow,map_pow,div_pow,div_eq_mul_inv,pow_sub₀ _ en' jn] <;>ring
theorem homogenize {A B:F[X][X]} {p e h:F[X]} (en:e≠0)
 (rel:eval₂ ι (ι p/ι e) A*ι h=eval₂ ι (ι p/ι e) B):
 hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree:=by
 apply IsFractionRing.injective F[X] (RatFunc F)
 rw[map_mul,map_mul,map_mul,map_pow,map_pow,hom_eq A en,hom_eq B en,<-rel]
 ring
theorem first {A B:F[X][X]} {p e h:F[X]} (en:e≠0) (co:IsCoprime e p)
 (lt:A.natDegree<B.natDegree)
 (rel:hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree):
 e∣B.leadingCoeff:=by
 have ud:e∣hom B p e:=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_lt lt
  rw[hk,pow_succ,pow_add] at rel
  refine ⟨hom A p e*h*e^k,mul_right_cancel₀ (pow_ne_zero A.natDegree en) ?_⟩
  linear_combination -rel
 unfold hom at ud
 rw[Finset.sum_range_succ] at ud
 have sm:e∣∑i∈Finset.range B.natDegree,form B p e i:=by
  apply Finset.dvd_sum;intro i hi
  exact dvd_mul_of_dvd_right (dvd_pow_self e (by have:=Finset.mem_range.mp hi;omega)) _
 have le:=(dvd_add_right sm).mp ud
 rw[form,tsub_self,pow_zero,mul_one,coeff_natDegree] at le
 exact co.pow_right.dvd_of_dvd_mul_right le
theorem degForm {A:F[X][X]} {p e:F[X]} {d j:ℕ} (dp:p.natDegree=e.natDegree+d)
 (hj:j<=A.natDegree):
 (form A p e j).natDegree<=(A.coeff j).natDegree+A.natDegree*e.natDegree+j*d:=by
 apply natDegree_mul_le.trans
 apply (Nat.add_le_add natDegree_mul_le (le_refl _)).trans
 rw[natDegree_pow,natDegree_pow,dp,Nat.sub_mul, Nat.mul_add]
 have:=Nat.mul_le_mul_right e.natDegree hj
 omega
theorem degHom {A:F[X][X]} {p e:F[X]} {d m:ℕ} (dp:p.natDegree=e.natDegree+d)
 (ha:∀i,(A.coeff i).natDegree<=m):
 (hom A p e).natDegree<=m+A.natDegree*e.natDegree+A.natDegree*d:=by
 apply natDegree_sum_le_of_forall_le
 intro j hj
 have lt:j<=A.natDegree:=by simpa using Finset.mem_range.mp hj
 exact (degForm dp lt).trans (Nat.add_le_add (Nat.add_le_add_right (ha j) _) (Nat.mul_le_mul_right _ lt))
theorem topHom {A:F[X][X]} {p e:F[X]} {d:ℕ} (dp:p.natDegree=e.natDegree+d)
 (an:A≠0) (pn:p≠0)
 (cap:∀i,i<A.natDegree->(A.coeff i).natDegree<(A.natDegree-i)*d):
 hom A p e≠0 /\ (hom A p e).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
 unfold hom
 rw[Finset.sum_range_succ,show form A p e A.natDegree=A.leadingCoeff*p^A.natDegree by simp [form]]
 have ln:=mul_ne_zero (leadingCoeff_ne_zero.mpr an) (pow_ne_zero A.natDegree pn)
 have dd:(A.leadingCoeff*p^A.natDegree).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
  rw[natDegree_mul (leadingCoeff_ne_zero.mpr an) (pow_ne_zero _ pn),natDegree_pow,dp];ring
 by_cases ad:A.natDegree=0
 .rw[ad,Finset.range_zero,Finset.sum_empty,zero_add]
  rw[ad] at ln dd
  exact ⟨ln,dd⟩
 have low:(∑j∈Finset.range A.natDegree, form A p e j).natDegree<(A.leadingCoeff*p^A.natDegree).natDegree:=by
  have dd0:=cap 0 (by omega)
  rw[tsub_zero] at dd0
  apply lt_of_le_of_lt _ (show (A.leadingCoeff*p^A.natDegree).natDegree-1<(A.leadingCoeff*p^A.natDegree).natDegree by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have ih:=Finset.mem_range.mp hi
  have c:=cap i ih
  rw[Nat.sub_mul] at c
  apply (degForm dp ih.le).trans;omega
 rw[natDegree_add_eq_right_of_natDegree_lt low]
 exact ⟨by intro e;have h:=natDegree_add_eq_right_of_natDegree_lt low;rw[e,natDegree_zero] at h;omega,dd⟩
def Range (c n:ℕ):Prop:=(n=4 /\ c<=170) \/ (n=5 /\ c<=129) \/ (n=6 /\ c<=101) \/ (n=7 /\ c<=81)
theorem rough {c n m M r a b e:ℕ} (rg:Range c n)
 (an:a<=n) (bn:b<=n) (ep:e+4<=c)
 (hr:M<=(a+b)*m) (dr:r=e+M)
 (h:64*m<=max (r+32*a) (max (c+M) (32+r)+32*b)):
 m<=6 /\ r+32<256:=by
 have hh:=hr.trans (Nat.mul_le_mul_right m (Nat.add_le_add an bn))
 unfold Range at rg
 rcases rg with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at hh <;> omega
theorem delta {a b d m q:ℕ} (db:b<=7) (da:4<=d) (ub:d<=170)
 (dv:d=4\/∃i:ℕ,1 <= i /\ 8*i=d) (ma:m<=6) (qb:q<=6)
 (dd:m+a*d+512=q+b*d):b=a+4 /\ d=128:=by
 have lt:a<=b:=by
  by_contra! u
  have:=Nat.mul_le_mul_right d u.le;omega
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le lt
 rw[add_mul] at dd
 have ku:k<=7:=by omega
 interval_cases k <;> rcases dv with rfl|⟨i,_,di⟩ <;> omega
theorem fine {c n m M a b e:ℕ} (rg:Range c n) (bn:b<=n)
 (ep:c=e+128) (ba:b=a+4) (em:e<=m)
 (hr:M<=(a+b)*m)
 (h:64*m<=max (e+M+32*a) (max (c+M) (32+(e+M))+32*b)):
 a<=1 /\ e+M<32:=by
 unfold Range at rg
 have ha:a<=1:=by omega
 interval_cases a <;> subst b <;> omega
theorem wtSup {A:F[X][X]} {d:ℕ} (h:Wt d A):
 64*wdegBiDom 0 A<=d:=by
 have h0:wdegBiDom 0 A<=d/64:=by
  rw[urH]
  intro j i h1
  have:=h j i h1;omega
 omega
theorem wcoeff {A:F[X][X]} {d:ℕ} (h:wdegBiDom 0 A<=d) (j:ℕ):(A.coeff j).natDegree<=d:=by
 by_cases z:A.coeff j=0
 .simp[z]
 have q:=(urH 0 d A).mp h j _ (leadingCoeff_ne_zero.mpr z)
 simpa using q
theorem wtFinal {A:F[X][X]} {r:ℕ} (h:Wt (r+32*A.natDegree) A)
 (c:r+32<256) (m:wdegBiDom 0 A<=6) {d:ℕ} (d4:4<=d):
 ∀j,j<A.natDegree->(A.coeff j).natDegree<(A.natDegree-j)*d:=by
 intro j hj
 have u:=Nat.mul_le_mul_left (A.natDegree-j) d4
 have z:=wcoeff m j
 by_cases zz:A.coeff j=0
 .rw[zz,natDegree_zero];omega
 have:=h.coeff zz;omega
theorem wtTiny {A:F[X][X]} {l:F[X]} (a:A.natDegree<=1) (an:A≠0)
 (dl:l.natDegree=32)
 (h:Wt ((eval₂ φ l A).natDegree+32*A.natDegree) A)
 (sm:(eval₂ φ l A).natDegree<32):
 A.natDegree=0 /\ (eval₂ φ l A).natDegree=0:=by
 have z0:(A.coeff 0).natDegree=0:=by
  by_cases z:A.coeff 0=0
  .simp[z]
  have:=h.coeff z;omega
 by_cases v:A.natDegree=0
 .refine ⟨v,?_⟩
  rw[eq_C_of_natDegree_eq_zero v,eval₂_C,iterateFrobenius_def,natDegree_pow,z0,mul_zero]
 have n:A.natDegree=1:=by omega
 have zn:A.coeff 1≠0:=by rw[<-n];exact leadingCoeff_ne_zero.mpr an
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 rw[eval₂_eq_sum_range,n] at sm
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one,iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at sm
 have d:((A.coeff 0)^64).natDegree<((A.coeff 1)^64*l).natDegree:=by
  rw[natDegree_pow,z0,natDegree_mul (pow_ne_zero _ zn) ln,dl];omega
 rw[natDegree_add_eq_right_of_natDegree_lt d,natDegree_mul (pow_ne_zero _ zn) ln,dl] at sm
 omega
theorem homGap {A B:F[X][X]} {p e h:F[X]} {d:ℕ} (en:e≠0)
 (dh:h.natDegree=512) (ag:hom A p e≠0)
 (rel:hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree)
 (ad:(hom A p e).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d):
 A.leadingCoeff.natDegree+A.natDegree*d+512+B.natDegree*e.natDegree=(hom B p e).natDegree:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have bg:hom B p e≠0:=left_ne_zero_of_mul (rel ▸ mul_ne_zero (mul_ne_zero ag hn) (pow_ne_zero _ en))
 have hh:=congrArg Polynomial.natDegree rel
 rw[natDegree_mul (mul_ne_zero ag hn) (pow_ne_zero _ en),natDegree_mul ag hn,natDegree_mul bg (pow_ne_zero _ en),
   natDegree_pow,natDegree_pow,ad,dh] at hh
 omega
theorem size74 [IsAlgClosed F] (η:BF64 →+* F)
 {A B:F[X][X]} {p e:F[X]} {n:ℕ}
 (rg:Range (max p.natDegree e.natDegree) n)
 (an:A≠0) (bn:B≠0) (co:IsRelPrime A B)
 (da:A.natDegree<=n) (db:B.natDegree<=n)
 (en:e≠0) (cp:IsCoprime e p)
 (low:eval₂ ι (ι p/ι e) A*ι (linear η rowH)=eval₂ ι (ι p/ι e) B)
 (high:p*eval₂ φ (linear η ueg) A=e*(linear η rowY*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):
 A.natDegree=0 /\ A.leadingCoeff.natDegree=0 /\ B.natDegree=4 /\ p.natDegree=128 /\ e.natDegree=0 /\
 Wt 256 B:=by
 let l:=linear η ueg
 let y:=linear η rowY
 let s:=basis η
 let N:=eval₂ φ l A
 let T:=eval₂ φ l B
 let m:=max (wdegBiDom 0 A) (wdegBiDom 0 B)
 have ah:wdegBiDom 0 A<=m:=le_max_left _ _
 have bh:wdegBiDom 0 B<=m:=le_max_right _ _
 have nn:n<=7:=by unfold Range at rg;omega
 have d1:=da.trans nn
 have d2:=db.trans nn
 have nz:=(s.slots an d1).1
 have wa:=(s.slots an d1).2.2.1
 have wb:=(s.slots bn d2).2.2.1
 change Wt (N.natDegree+32*A.natDegree) A at wa
 change Wt (T.natDegree+32*B.natDegree) B at wb
 have jump:=s.jump an d1 d2 en high
 have ep:e.natDegree+4<=p.natDegree:=by rcases jump with h|⟨i,_,_⟩ <;> omega
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at ep;omega
 rw[max_eq_left (by omega:p.natDegree>=e.natDegree)] at rg
 change p*N=e*(y*N+T) at high
 obtain ⟨M,em⟩:=cp.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,high⟩)
 have mn:M≠0:=by intro z;rw[z,mul_zero] at em;exact nz em
 have wm:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[em] at high
  linear_combination -high
 have ndeg:N.natDegree=e.natDegree+M.natDegree:=by rw[em,natDegree_mul en mn]
 obtain ⟨k,kn,dk⟩:=u1v η
 have hr:M.natDegree<=(A.natDegree+B.natDegree)*m:=
  height an bn co d1 d2 ah bh dk kn mn (by change M∣N;rw[em];exact dvd_mul_left ..)
   (by change M∣T;rw[wm];exact dvd_mul_left ..)
 have tdeg:T.natDegree<=max (p.natDegree+M.natDegree) (32+N.natDegree):=by
  have eq:T=p*M-y*N:=by rw[em,wm];ring
  rw[eq]
  have dy:y.natDegree=32:=(unt η).dy
  exact (natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le (natDegree_mul_le.trans (by rw[dy])))
 have hw:64*m<=max (N.natDegree+32*A.natDegree) (max (p.natDegree+M.natDegree) (32+N.natDegree)+32*B.natDegree):=by
  have aa:=wtSup wa;have bb:=wtSup wb
  unfold m
  obtain le|le:=le_total (wdegBiDom 0 A) (wdegBiDom 0 B)
  .rw[max_eq_right le]
   exact le_max_of_le_right (bb.trans (Nat.add_le_add_right tdeg _))
  rw[max_eq_left le];exact le_max_of_le_left aa
 obtain ⟨m6,small⟩:=rough rg da db ep hr ndeg hw
 let d:=p.natDegree-e.natDegree
 have dp:p.natDegree=e.natDegree+d:=by unfold d;omega
 have d4:4<=d:=by omega
 have dv:d=4\/∃i:ℕ,1 <= i /\ 8*i=d:=by
  rcases jump with j|⟨i,ij,h⟩
  .exact Or.inl (by omega)
  .exact Or.inr ⟨i,ij,by omega⟩
 have ub:d<=170:=by clear * - rg dp;unfold Range at rg;omega
 have rel:=homogenize en low
 obtain ⟨ag,ad⟩:=topHom dp an pn (wtFinal wa small (ah.trans m6) d4)
 have hd:=homGap en (degH67 η) ag rel ad
 have mb:=bh.trans m6
 have bb:=degHom dp (wcoeff mb)
 have dg:64<d:=by
  by_contra! le
  have :=Nat.mul_le_mul d2 le;omega
 have lg:∀j,j<B.natDegree->(B.coeff j).natDegree<(B.natDegree-j)*d:=by
  intro j hj
  have:=Nat.mul_le_mul_right d (show 1<=B.natDegree-j by omega)
  have:=wcoeff mb j; omega
 obtain ⟨bg,bd⟩:=topHom dp bn pn lg
 have ma:A.leadingCoeff.natDegree<=6:=wcoeff (ah.trans m6) _
 have mb':B.leadingCoeff.natDegree<=6:=wcoeff mb _
 obtain ⟨ba,dd⟩:=delta (a:=A.natDegree) d2 d4 ub dv ma mb' (by omega)
 have ee:e.natDegree<=m:=by
  exact (natDegree_le_of_dvd (first en cp (by omega) rel) (leadingCoeff_ne_zero.mpr bn)).trans (wcoeff bh _)
 rw[ndeg] at hw
 obtain ⟨a1,n32⟩:=fine rg db (by omega) ba ee hr hw
 obtain ⟨a0,n0⟩:=wtTiny a1 an s.dl wa (ndeg.trans_lt n32)
 change N.natDegree=0 at n0
 have lea:=wa.coeff (leadingCoeff_ne_zero.mpr an)
 change 64*A.leadingCoeff.natDegree+32*A.natDegree<=_ at lea
 exact ⟨a0,by omega,by omega,by omega,by omega,wb.inc (by omega)⟩
theorem sqBound {l y:F[X]} (s:Shape l y) (a b c:F[X]):
 let w:=a^64*l^2+b^64*l+c^64
 (a≠0->64*a.natDegree+16<=w.natDegree) /\
 (w.natDegree<=128→a.natDegree<=1 /\ b.natDegree<=1):=by
 intro w
 let B:=C s.β*a^64+b^64
 let G:=a^64*s.q+c^64
 have ha:Block (a^64):=⟨a,rfl⟩
 have hb:Block B:=(ha.sc _).add ⟨b,rfl⟩
 have hg:Block G:=(ha.mul s.dq).add ⟨c,rfl⟩
 have eq:w=a^64*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain ⟨ab,bb,_,_⟩:=u4i s ha hb hg
 rw[<-eq,natDegree_pow] at ab
 rw[<-eq] at bb
 have ac:a≠0->64*a.natDegree+16<=w.natDegree:=fun n=>ab (pow_ne_zero _ n)
 refine ⟨ac,?_⟩
 intro h
 have da:a.natDegree<=1:=by
  by_cases z:a=0
  .simp[z]
  have:=ac z;omega
 have db:B.natDegree<=96:=by
  by_cases z:B=0
  .simp[z]
  have:=bb z;omega
 have be:b^64=B-C s.β*a^64:=by unfold B;ring
 have bv:64*b.natDegree<=96:=by
  rw[<-natDegree_pow,be]
  apply (natDegree_sub_le _ _).trans (max_le db _)
  apply (natDegree_C_mul_le _ _).trans;rw[natDegree_pow];omega
 exact ⟨da,by omega⟩
theorem d2zero (p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
theorem d126 {t:F[X]} (dt:t.natDegree=128):(derivative t).natDegree<=126:=by
 have d:=natDegree_derivative_le t
 by_contra! bad
 have eq:(derivative t).natDegree=127:=by omega
 have nz:derivative t≠0:=by intro z;rw[z,natDegree_zero] at eq;omega
 have w:=(leadingCoeff_ne_zero.mpr nz)
 rw[leadingCoeff,eq,coeff_derivative] at w
 have q:(128:F)=0:=by
  rw[show (128:F)=64*2 by ring,CharTwo.two_eq_zero,mul_zero]
 exact w (by norm_num;rw[q];exact Or.inr rfl)
theorem d1zero {p:F[X]} (dp:p.natDegree<=1) (z:derivative p=0):p.natDegree=0:=by
 by_contra! bad
 have e:p.natDegree=1:=by omega
 have ne:p≠0:=by intro nz;rw[nz,natDegree_zero] at e;omega
 have h:=(leadingCoeff_ne_zero.mpr ne)
 rw[leadingCoeff,e] at h
 have u:=congrArg (fun a:F[X]=>a.coeff 0) z
 simp[coeff_derivative] at u;exact h u
theorem simple {p:F[X]} (d:p.natDegree=0):derivative p=0:=by rw[eq_C_of_natDegree_eq_zero d,derivative_C]
theorem thin4 {t h a b c d g:F[X]} (dt:t.natDegree=128) (dh:h.natDegree=512)
 (db:b.natDegree<=2) (dc:c.natDegree<=3) (dd:d.natDegree<=3) (dg:g.natDegree<=4)
 (low:h=a*t^4+b*t^3+c*t^2+d*t+g):a.natDegree=0:=by
 by_cases az:a=0
 .simp[az]
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have dw:(a*t^4).natDegree=a.natDegree+512:=by rw[natDegree_mul az (pow_ne_zero _ tn),natDegree_pow,dt]
 have r:(b*t^3+c*t^2+d*t+g).natDegree<=386:=by
  have db':(b*t^3).natDegree<=386:=natDegree_mul_le.trans (by rw[natDegree_pow,dt];omega)
  have dc':(c*t^2).natDegree<=386:=natDegree_mul_le.trans (by rw[natDegree_pow,dt];omega)
  have dd':(d*t).natDegree<=386:=natDegree_mul_le.trans (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le db' dc')) dd')) (dg.trans (by decide)))
 have eq:h=a*t^4+(b*t^3+c*t^2+d*t+g):=by rw[low];ring
 have v:=natDegree_add_eq_left_of_natDegree_lt (show (b*t^3+c*t^2+d*t+g).natDegree<(a*t^4).natDegree by omega)
 rw[<-eq] at v
 omega
theorem thin3 {l y t h a b c d g:F[X]} (s:Shape l y)
 (dt:t.natDegree=128) (dh:(derivative h).natDegree=0)
 (dl:(derivative l).natDegree=0) (ln:derivative l≠0) (dy:(derivative y).natDegree=0)
 (da:a.natDegree=0) (dc:c.natDegree<=3) (dd:d.natDegree<=3) (dg:g.natDegree<=4)
 (low:h=a*t^4+b*t^3+c*t^2+d*t+g)
 (high:t=y+(a^64*l^4+b^64*l^3+c^64*l^2+d^64*l+g^64)):
 b=0:=by
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have d4 (p:F[X]):derivative (p^4)=0:=by rw[show p^4=(p^2)^2 by ring,d2zero]
 have d3 (p:F[X]):derivative (p^3)=p^2*derivative p:=by
  rw[show p^3=p^2*p by ring,derivative_mul,d2zero,zero_mul,zero_add]
 have dhh:derivative h=derivative b*t^3+(b*t^2*derivative t+
    (derivative c*t^2+derivative d*t+d*derivative t+derivative g)):=by
  rw[low];simp only[map_add,derivative_mul,d2zero,d3,d4,simple da];ring
 have dtt:derivative t=derivative y+(b^64*l^2+d^64)*derivative l:=by
  conv => lhs;rw[high]
  simp only[map_add,derivative_mul,d2zero,d3,d4,u0E];ring
 by_contra bn
 let u:=b^64*l^2+d^64
 have ab:64*b.natDegree+16<=u.natDegree:=by
  simpa [u] using (sqBound s b 0 d).1 bn
 have un:u≠0:=by intro z;rw[z,natDegree_zero] at ab;omega
 have du:(u*derivative l).natDegree=u.natDegree:=by rw[natDegree_mul un ln,dl,add_zero]
 have dt':(derivative t).natDegree=u.natDegree:=by
  rw[dtt,natDegree_add_eq_right_of_natDegree_lt (show (derivative y).natDegree<(u*derivative l).natDegree by omega),du]
 have td:=d126 dt
 have bt:b.natDegree<=1:=by omega
 have nz:derivative t≠0:=by intro z;rw[z,natDegree_zero] at dt';omega
 let V:=derivative c*t^2+derivative d*t+d*derivative t+derivative g
 have vd:V.natDegree<=258:=by
  have gc:=natDegree_derivative_le c
  have gd:=natDegree_derivative_le d
  have gg:=natDegree_derivative_le g
  have c1:(derivative c*t^2).natDegree<=258:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have d1:(derivative d*t).natDegree<=258:=natDegree_mul_le.trans (by omega)
  have e1:(d*derivative t).natDegree<=258:=natDegree_mul_le.trans (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le ((natDegree_add_le _ _).trans (max_le c1 d1)) e1)) (by omega))
 have br:(b*t^2*derivative t).natDegree=b.natDegree+256+(derivative t).natDegree:=by
  rw[natDegree_mul (mul_ne_zero bn (pow_ne_zero _ tn)) nz,natDegree_mul bn (pow_ne_zero _ tn),natDegree_pow,dt]
 have br':(b*t^2*derivative t+V).natDegree=(b*t^2*derivative t).natDegree:=
  natDegree_add_eq_left_of_natDegree_lt (by omega)
 change derivative h=_+(b*t^2*derivative t+V) at dhh
 by_cases z:derivative b=0
 .rw[z,zero_mul,zero_add] at dhh;rw[dhh] at dh;omega
 have bd:(derivative b*t^3).natDegree=(derivative b).natDegree+384:=by
  rw[natDegree_mul z (pow_ne_zero _ tn),natDegree_pow,dt]
 rw[dhh,natDegree_add_eq_left_of_natDegree_lt (by omega)] at dh
 omega
theorem thin2 {l y t h a c d g:F[X]} (s:Shape l y)
 (dt:t.natDegree=128) (dh:(derivative h).natDegree=0)
 (da:a.natDegree=0) (dg:g.natDegree<=4)
 (low:h=a*t^4+c*t^2+d*t+g)
 (high:t=y+(a^64*l^4+c^64*l^2+d^64*l+g^64)):
 c.natDegree=0 /\ d.natDegree=0:=by
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have hd:(c^64*l^2+d^64*l+g^64).natDegree<=128:=by
  have e:c^64*l^2+d^64*l+g^64=t-y-a^64*l^4:=by rw[high];ring
  rw[e]
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le dt.le (s.dy.trans_le (by decide)))) ?_
  apply natDegree_mul_le.trans;rw[natDegree_pow,natDegree_pow,da,s.dl]
 obtain ⟨c1,d1⟩:=(sqBound s c d g).2 hd
 have d4 (p:F[X]):derivative (p^4)=0:=by rw[show p^4=(p^2)^2 by ring,d2zero]
 have dhh:derivative h=derivative c*t^2+(derivative d*t+(d*derivative t+derivative g)):=by
  rw[low];simp only[map_add,derivative_mul,d2zero,d4,simple da];ring
 have td:=d126 dt
 have gg:=natDegree_derivative_le g
 have df:(d*derivative t+derivative g).natDegree<=127:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have dc:derivative c=0:=by
  by_contra z
  have ud:=natDegree_derivative_le d
  have de:(derivative d*t+(d*derivative t+derivative g)).natDegree<=128:=
   (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (df.trans (by decide)))
  have q:=natDegree_mul z (pow_ne_zero 2 tn)
  rw[natDegree_pow,dt] at q
  rw[dhh,natDegree_add_eq_left_of_natDegree_lt (by omega)] at dh;omega
 rw[dc,zero_mul,zero_add] at dhh
 refine ⟨d1zero c1 dc,d1zero d1 ?_⟩
 by_contra z
 have q:=natDegree_mul z tn
 rw[dhh,natDegree_add_eq_left_of_natDegree_lt (by omega)] at dh;omega
theorem join74 {l y t h a c d g:F[X]}
 (low:h=a*t^4+c*t^2+d*t+g)
 (high:t=y+(a^64*l^4+c^64*l^2+d^64*l+g^64)):
 y+h^64=t+d^64*(l+t^64)+c^64*(l+t^64)^2+a^64*(l+t^64)^4:=by
 rw[low,plus64,plus64,plus64,mul_pow,mul_pow,mul_pow,CharTwo.add_sq]
 rw[show (l+t^64)^4=((l+t^64)^2)^2 by ring,CharTwo.add_sq,CharTwo.add_sq]
 linear_combination (norm := (ring_nf;try simp [CharTwo.two_eq_zero])) -high
theorem uAPg (η:BF64 →+* F):
 linear η row21=linear η ueg+(linear η ujv)^64:=by
 have j:row21=plus ueg (ucw.shift 6 ujv):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl
def NoSmall (η:BF64 →+* F):Prop:=∀ (U:F[X]) (x y z:F),
 linear η row21=U+C x*U^64+C y*U^128+C z*U^256->U.natDegree<16384->False
theorem uBgq (η:BF64 →+* F) (no:NoSmall η) {t a b c d g:F[X]}
 (dt:t.natDegree=128)
 (db:b.natDegree<=2) (dc:c.natDegree<=3) (dd:d.natDegree<=3) (dg:g.natDegree<=4)
 (low:linear η rowH=a*t^4+b*t^3+c*t^2+d*t+g)
 (high:t=linear η rowY+(a^64*(linear η ueg)^4+b^64*(linear η ueg)^3+
  c^64*(linear η ueg)^2+d^64*linear η ueg+g^64)):False:=by
 have da:=thin4 dt (degH67 η) db dc dd dg low
 obtain ⟨r,nr,dr⟩:=u1v η
 have bz:=thin3 (unt η) dt (by rw[u0G,natDegree_C])
  (by rw[dr,natDegree_C]) (by rw[dr];exact C_ne_zero.mpr nr)
  (by rw[u0G,natDegree_C]) da dc dd dg low high
 rw[bz,zero_mul,add_zero] at low
 rw[bz,zero_pow (by decide),zero_mul,add_zero] at high
 obtain ⟨cz,dz⟩:=thin2 (unt η) dt (by rw[u0G,natDegree_C]) da dg low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp da
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp cz
 obtain ⟨w,we⟩:=natDegree_eq_zero.mp dz
 let l:=linear η ueg
 let U:=l+t^64
 apply no U ((w^64)^64) ((v^64)^64) ((u^64)^64)
 .rw[uAPg,high67,join74 low high,<-ue,<-ve,<-we]
  change l+(t+(C w)^64*U+(C v)^64*U^2+(C u)^64*U^4)^64=_
  simp only[plus64,mul_pow,map_pow,<-pow_mul]
  rw[<-add_assoc,<-add_assoc,<-add_assoc]
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=32:=(unt η).dl
 rw[natDegree_pow,dl,dt];decide
theorem live {A:F[X][X]} {x y:F[X]} (yn:y≠0) (cp:IsCoprime y x)
 (h:wdegBiDom 0 A<max x.natDegree y.natDegree) (an:A≠0):
 eval₂ ι (ι x/ι y) A≠0:=by
 let L:F[X][X]:=C y*Polynomial.X-C x
 have l0:L.coeff 0= -x:=by simp [L]
 have l1:L.coeff 1=y:=by simp [L]
 have lp:L.IsPrimitive:=by
  rw[isPrimitive_iff_isUnit_of_C_dvd]
  intro d hd
  rw[C_dvd_iff_dvd_coeff] at hd
  exact cp.isRelPrime (show d∣y by rw[<-l1];exact hd _) (show d∣x by simpa [l0] using hd 0)
 intro z
 have y1:ι y≠0:=fun u=>yn ((IsFractionRing.injective F[X] (RatFunc F)) (u.trans (map_zero ι).symm))
 have dd:L∣A:=by
  have dv:Polynomial.X-C (ι x/ι y)∣A.map ι:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_map];exact z)
  apply lp.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F)
  have le:L.map ι=C (ι y)*(Polynomial.X-C (ι x/ι y)):=by
   unfold L
   rw[Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.map_C,mul_sub,<-map_mul,mul_div_cancel₀ _ y1]
  rw[le];exact (isUnit_C.mpr y1.isUnit).mul_left_dvd.mpr dv
 obtain ⟨v,eq⟩:=dd
 have ln:L≠0:=by intro z;apply an;rw[eq,z,zero_mul]
 have vn:v≠0:=by intro z;apply an;rw[eq,z,mul_zero]
 have lx:=wcoeff (le_refl (wdegBiDom 0 L)) 0
 have ly:=wcoeff (le_refl (wdegBiDom 0 L)) 1
 rw[l0,natDegree_neg] at lx;rw[l1] at ly
 rw[eq,uACf 0 ln vn] at h
 omega
theorem uDGs [IsAlgClosed F] (η:BF64 →+* F) (no:NoSmall η)
 {A B:F[X][X]} {p e:F[X]} {n:ℕ}
 (rg:Range (max p.natDegree e.natDegree) n)
 (an:A≠0) (bn:B≠0) (co:IsRelPrime A B)
 (da:A.natDegree<=n) (db:B.natDegree<=n)
 (en:e≠0) (cp:IsCoprime e p)
 (low:eval₂ ι (ι p/ι e) A*ι (linear η rowH)=eval₂ ι (ι p/ι e) B)
 (high:p*eval₂ φ (linear η ueg) A=e*(linear η rowY*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):False:=by
 obtain ⟨a0,ca,b4,dp,de,wb⟩:=size74 η rg an bn co da db en cp low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp de
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp ca
 have un:u≠0:=by intro z;apply en;rw[<-ue,z,map_zero]
 have vn:v≠0:=by intro z;apply leadingCoeff_ne_zero.mpr an;rw[<-ve,z,map_zero]
 have aeq:A=C (C v):=by rw[ve,leadingCoeff,a0];exact eq_C_of_natDegree_eq_zero a0
 let t:=C u⁻¹*p
 let D:=C (C v⁻¹)*B
 have ce:C u⁻¹*e=1:=by rw[<-ue,<-map_mul,inv_mul_cancel₀ un,map_one]
 have ac:C (C v⁻¹)*A=1:=by rw[aeq,<-map_mul,<-map_mul,inv_mul_cancel₀ vn,map_one,map_one]
 have dt:t.natDegree=128:=by
  unfold t;rw[natDegree_C_mul (inv_ne_zero un),dp]
 have wd:Wt 256 D:=((Wt.cons (C v⁻¹)).mul wb).inc (by rw[natDegree_C])
 have deg:D.natDegree<=4:=(natDegree_mul_le.trans (by rw[natDegree_C,b4,zero_add]))
 have cap (j k:ℕ) (u:256<64*(k+1)+32*j):(D.coeff j).natDegree<=k:=by
  by_cases z:D.coeff j=0
  .simp[z]
  have:=wd.coeff z;omega
 have tv:ι t=ι p/ι e:=by
  have en':ι e≠0:=fun z=>en ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
  rw[eq_div_iff en',<-map_mul]
  unfold t;rw[mul_right_comm,ce,one_mul]
 have orig:linear η rowH=D.eval t:=by
  apply IsFractionRing.injective F[X] (RatFunc F)
  rw[<-eval₂_at_apply,tv]
  unfold D
  rw[eval₂_mul,<-low,<-mul_assoc,<-eval₂_mul,ac,eval₂_one,one_mul]
 have up:t=linear η rowY+eval₂ φ (linear η ueg) D:=by
  let l:=linear η ueg
  let y:=linear η rowY
  let L:=eval₂ φ l A
  let R:=eval₂ φ l B
  let V:=eval₂ φ l (C (C v⁻¹))
  have eq:V*L=1:=by unfold V L;rw[<-eval₂_mul,ac,eval₂_one]
  change p*L=e*(y*L+R) at high
  change t=y+eval₂ φ l D
  unfold D;rw[eval₂_mul]
  change t=y+V*R
  have f:t*L=y*L+R:=by
   unfold t;rw[mul_assoc,high,<-mul_assoc,ce,one_mul]
  linear_combination V*f-(t-y)*eq
 apply uBgq η no (a:=D.coeff 4) dt (cap 3 2 (by decide)) (cap 2 3 (by decide))
    (cap 1 3 (by decide)) (cap 0 4 (by decide))
 .rw[orig,eval_eq_sum_range' (show D.natDegree<5 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one]
  ring
 rw[eval₂_eq_sum_range' φ (show D.natDegree<5 by omega)] at up
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,iterateFrobenius_def,
   show (2:ℕ)^6=64 by decide] at up
 linear_combination up
theorem cancelled [IsAlgClosed F] (η:BF64 →+* F) (no:NoSmall η)
 {A B:F[X][X]} {p e:F[X]} {n:ℕ}
 (rg:Range (max p.natDegree e.natDegree) n)
 (da:A.natDegree<=n) (db:B.natDegree<=n)
 (en:e≠0) (cp:IsCoprime e p)
 (av:eval₂ ι (ι p/ι e) A≠0) (al:eval₂ φ (linear η ueg) A≠0)
 (low:eval₂ ι (ι p/ι e) A*ι (linear η rowH)=eval₂ ι (ι p/ι e) B)
 (high:p*eval₂ φ (linear η ueg) A=e*(linear η rowY*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):False:=by
 have an:A≠0:=by intro z;rw[z,eval₂_zero] at av;exact av rfl
 have bn:B≠0:=by
  intro z;rw[z,eval₂_zero] at low
  have hh:ι (linear η rowH)=0:=(mul_eq_zero.mp low).resolve_left av
  have hw:linear η rowH=0:=(IsFractionRing.injective F[X] (RatFunc F)) (hh.trans (map_zero ι).symm)
  have:=degH67 η;rw[hw,natDegree_zero] at this;omega
 obtain ⟨P,Q,G,co,ga,gb⟩:=UniqueFactorizationMonoid.exists_reduced_factors A an B
 rw[<-ga] at da av al
 rw[<-gb] at db
 rw[<-ga,<-gb,eval₂_mul,eval₂_mul] at high low
 rw[eval₂_mul] at av al
 have gn:G≠0:=by intro z;rw[z,zero_mul] at ga;exact an ga.symm
 have pn:P≠0:=by intro z;rw[z,mul_zero] at ga;exact an ga.symm
 have qn:Q≠0:=by intro z;rw[z,mul_zero] at gb;exact bn gb.symm
 rw[natDegree_mul gn pn] at da;rw[natDegree_mul gn qn] at db
 apply uDGs η no rg pn qn co (by omega) (by omega) en cp
 .apply mul_left_cancel₀ (left_ne_zero_of_mul av)
  rw[<-mul_assoc];exact low
 apply mul_left_cancel₀ (left_ne_zero_of_mul al)
 linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.ucG.H74
