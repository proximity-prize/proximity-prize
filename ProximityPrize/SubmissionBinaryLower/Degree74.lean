import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep30473
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.DE.H74
open Polynomial ukp u3V
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation "φ" => (iterateFrobenius F[X] 2 6)
lemma jbE{A B:F[X][X]}{q:F[X]}{a b s:ℕ}(k:s<=a+b)
 (d:∀j,j<s->q∣A.coeff j)(e:∀j,j<s->q∣B.coeff j):
 q^s∣resultant A B a b:=by
 let w:ℕ->F[X]:=fun j=>if j<s then q else 1
 have l:(∏j:Fin (a+b),w j.val)=q^s:=by
  rw[Fin.prod_univ_eq_prod_range w]
  have m:Finset.range s⊆Finset.range (a+b):=Finset.range_mono k
  rw[<-Finset.prod_subset m (f:=w) (by intro i _ c;exact if_neg (mt Finset.mem_range.mpr c))]
  rw[Finset.prod_congr (rfl:Finset.range s=_) (g:=fun _=>q) (by intro i c;exact if_pos (Finset.mem_range.mp c))]
  simp
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 rw[<-l,<-Equiv.prod_comp σ (fun i=>w i.val)]
 apply Finset.prod_dvd_prod_of_dvd
 intro i _
 dsimp[w]
 split
 ·rename_i h
  induction i using Fin.addCases<;>simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right]<;>
   split<;>first | exact dvd_zero _ | exact d _ (lt_of_le_of_lt (Nat.sub_le _ _) h) | exact e _ (lt_of_le_of_lt (Nat.sub_le _ _) h)
 exact one_dvd _
lemma fT0{A:F[X][X]}{l:F[X]}{s:ℕ}{x w:F}(u:w^64=l.eval x)
 (k:(derivative l).eval x≠0)
 (a:(Polynomial.X-C x)^s∣eval₂ φ l A):
 ∀ j,j<s->j<64->Polynomial.X-C x∣(taylor (C w) A).coeff j:=by
 let q:=Polynomial.X-C x
 have v:q≠0:=X_sub_C_ne_zero x
 obtain⟨r,hr⟩:=dvd_iff_isRoot.mpr (show IsRoot (l-C (l.eval x)) x by simp[IsRoot])
 have y:r.eval x≠0:=by
  have h:=congrArg (fun p:F[X]=>(derivative p).eval x) hr
  simp[derivative_mul] at h
  exact h ▸ k
 let P:=taylor (C w) A
 have m:eval₂ φ (q*r) P=eval₂ φ l A:=by
  unfold P q
  rw[taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,<-hr]
  rw[iterateFrobenius_def,show (2:ℕ)^6=64 by decide]
  rw[<-map_pow,u,sub_add_cancel]
 rw[<-m] at a
 intro j
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  intro t e
  by_cases o:P.natDegree<j
  ·change q∣P.coeff j;rw[coeff_eq_zero_of_natDegree_lt o];exact dvd_zero _
  let z:ℕ->F[X]:=fun i=>(P.coeff i)^64*(q*r)^i
  have g:q^(j+1)∣∑i∈Finset.range (P.natDegree+1),z i:=by
   rw[eval₂_eq_sum_range] at a
   simp only[iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at a
   exact dvd_trans (pow_dvd_pow q t) a
  have f:q^(j+1)∣∑i∈(Finset.range (P.natDegree+1)).erase j,z i:=by
   apply Finset.dvd_sum
   intro i n
   rcases lt_or_gt_of_ne (Finset.mem_erase.mp n).1 with c|c
   ·exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow q e) (pow_dvd_pow_of_dvd (ih i c oT oT) 64)) _
   exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow q c) (pow_dvd_pow_of_dvd (dvd_mul_right q r) i)) _
  rw[<-Finset.add_sum_erase _ z (Finset.mem_range.mpr (show j<P.natDegree+1 by omega))] at g
  have d:q^j*q∣q^j*((P.coeff j)^64*r^j):=by
   rw[<-pow_succ,mul_left_comm,<-mul_pow]
   exact(dvd_add_left f).mp g
  have b:=dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left (pow_ne_zero j v)).mp d)
  change (((P.coeff j)^64*r^j).eval x)=0 at b
  rw[eval_mul,eval_pow,eval_pow] at b
  exact dvd_iff_isRoot.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp b).resolve_right (pow_ne_zero j y)))
lemma fTZ{A:F[X][X]}{q w:F[X]}(h:∀ j,j<=A.natDegree->q∣(taylor w A).coeff j):
 C q∣A:=by
 have b:C q∣taylor w A:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  by_cases c:i<=A.natDegree
  ·exact h i c
  rw[coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor];omega)]
  exact dvd_zero _
 obtain⟨P,hP⟩:=b
 have a:=congrArg (taylor (-w)) hP
 rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at a
 exact⟨_,a⟩
lemma height[PerfectRing F 2] [IsAlgClosed F]{A B:F[X][X]}{M l:F[X]}{m:ℕ}
 (f:A≠0)(u:B≠0)(k:IsRelPrime A B)
 (O:A.natDegree<=7)(db:B.natDegree<=7)
 (b:wdegBi 0 A<=m)(c:wdegBi 0 B<=m)
 {z:F}(I:derivative l=C z)(N:z≠0)
 (p:M≠0)(J:M∣eval₂ φ l A)(K:M∣eval₂ φ l B):
 M.natDegree<=(A.natDegree+B.natDegree)*m:=by
 let R:=resultant A B A.natDegree B.natDegree
 have r:R≠0:=by
  apply u8Z A B f u
  intro q b c
  have L:q≠0:=by
   rintro rfl
   exact(Polynomial.map_ne_zero_iff (IsFractionRing.injective F[X] (RatFunc F))).mpr f (zero_dvd_iff.mp b)
  obtain⟨g,gp,gn,gd,ga⟩:=u4M q L
  have E:=k (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans b))
    (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans c))
  exact ga.isUnit (E.map (Polynomial.mapRingHom _))
 have D:M∣R:=by
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots p
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,le_rootMultiplicity_iff r]
  let s:=M.rootMultiplicity x
  let w:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
  have o:w^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
  have n:(derivative l).eval x≠0:=by rw[I,eval_C];exact N
  have a:(Polynomial.X-C x)^s∣M:=(le_rootMultiplicity_iff p).mp le_rfl
  have e:=fT0 o n (a.trans J)
  have h:=fT0 o n (a.trans K)
  have H:s<=A.natDegree+B.natDegree:=by
   by_contra! t
   have v:C (Polynomial.X-C x)∣A:=fTZ (w:=C w) (fun j G=>e j oT oT)
   have y:C (Polynomial.X-C x)∣B:=fTZ (w:=C w) (fun j G=>h j oT oT)
   exact not_isUnit_X_sub_C x (isUnit_C.mp (k v y))
  unfold R
  rw[<-resultant_taylor A B (C w),natDegree_taylor,natDegree_taylor]
  exact jbE H (fun i d=>e i d oT) (fun i d=>h i d oT)
 have q:=urX 0 m m A.natDegree B.natDegree A B b c le_rfl le_rfl
 apply(natDegree_le_of_dvd D r).trans
 apply q.trans
 rw[add_mul];omega
open Fq A67
def b8:List BF64:=[iU 3828924929920761374,iU 14240721500561113477,iU 9303739968813286176,iU 11700075222122209744]
def b4:List BF64:=[iU 4655007602207476566,iU 1603506920077662988,iU 17550820911784269750]
def b0:List BF64:=[iU 3839293728860960712,iU 17358731968553776273,iU 10450024245662253588]
private lemma wf:Fq.sq aWo=plus (plus b8 (Fq.scale (iU 837147975862317341) ueg)) (Fq.scale (iU 12973227672321369620) aWo):=by decide+kernel
private lemma wd:akR=plus (plus (plus (Fq.scale (iU 9966186532851526947) ueg) (Fq.scale (iU 13452271917889840253) aWo)) (Fq.scale (iU 11613306016430400812) b8)) b4:=by decide+kernel
private lemma wc:Fq.sq b8=plus (plus (Fq.scale (iU 3018771121568044343) aWo) (Fq.scale (iU 18205988264116003611) b8)) b0:=by decide+kernel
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
def basis(η:BF64 →+* F):Basis (linear η ueg) (linear η akR) where
 t:=linear η aWo
 z:=linear η b8
 r:=linear η b4
 u:=linear η b0
 q:=linear η [iU 3219054769039023589]
 β:=η (iU 10555525045555184428)
 a:=η (iU 837147975862317341)
 b:=η (iU 12973227672321369620)
 c:=η (iU 3018771121568044343)
 d:=η (iU 18205988264116003611)
 e:=η (iU 9966186532851526947)
 f:=η (iU 13452271917889840253)
 g:=η (iU 11613306016430400812)
 dl:=(unt η).dl
 dt:=(unt η).dt
 dz:=Kt η b8 3 oQ (by decide+kernel)
 dr:=Kt η b4 2 oQ (by decide+kernel)
 du:=ujC η _ 2 oQ
 dq:=ujC η _ 0 oQ
 low:=(unt η).low
 mid:=by unfold linear;rw[<-lsq,wf,afO,afO,amJ,amJ];rfl
 top:=by unfold linear;rw[<-lsq,wc,afO,afO,amJ,amJ];rfl
 high:=by
  unfold linear
  conv=>lhs;rw[wd,afO,afO,afO,amJ,amJ,amJ]
  rfl
variable {l y:F[X]}
def Span(l:F[X])(n:ℕ)(p:F[X]):Prop:=∃A:F[X][X],A.natDegree<=n/\eval₂ φ l A=p
namespace Span
variable {m n:ℕ}{p q:F[X]}
lemma add(a:Span l m p)(b:Span l n q):Span l (max m n) (p+q):=by
 obtain⟨A,da,rfl⟩:=a;obtain⟨B,db,rfl⟩:=b
 exact⟨A+B,(natDegree_add_le _ _).trans (max_le_max da db),eval₂_add _ _⟩
lemma mul(a:Span l m p)(b:Span l n q):Span l (m+n) (p*q):=by
 obtain⟨A,da,rfl⟩:=a;obtain⟨B,db,rfl⟩:=b
 exact⟨A*B,natDegree_mul_le.trans (Nat.add_le_add da db),eval₂_mul _ _⟩
lemma inc(a:Span l m p)(h:m<=n):Span l n p:=by
 obtain⟨A,da,rfl⟩:=a;exact⟨A,da.trans h,rfl⟩
lemma block(l p:F[X]):Span l 0 (p^64):=by
 refine⟨C p,by simp,?_⟩;rw[eval₂_C,iterateFrobenius_def];rfl
lemma sc[PerfectRing F 2](a:Span l m p)(k:F):Span l m (C k*p):=by
 let z:=((frobeniusEquiv F 2).symm^[6]) k
 have c:z^64=k:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 k 6
 have b:=(block l (C z)).mul a
 rwa[<-map_pow,c,zero_add] at b
lemma lx(l:F[X]):Span l 1 l:=⟨Polynomial.X,by simp,eval₂_X _ _⟩
end Span
lemma m1C{A B:F[X][X]}{m k:ℕ}(a:agy k A<=m)(b:agy k B<=m):
 agy k (A-B)<=m:=by
 rw[urH] at *
 intro j i h
 rw[coeff_sub,coeff_sub] at h
 by_cases v:(A.coeff j).coeff i=0
 ·exact b j i (fun u=>h (by rw[v,u,sub_self]))
 exact a j i v
lemma hWO{A B:F[X][X]}{m k:ℕ}(a:agy k A<=m)(b:agy k B<=m):
 agy k (A+B)<=m:=by
 rw[urH] at *
 intro j i h
 rw[coeff_add,coeff_add] at h
 by_cases v:(A.coeff j).coeff i=0
 ·exact b j i (fun u=>h (by rw[v,u,zero_add]))
 exact a j i v
def Wt(m:ℕ)(P:F[X][X]):Prop:=∀j i,(P.coeff j).coeff i≠0->64*i+32*j<=m
namespace Wt
variable {A B:F[X][X]}{m n:ℕ}
lemma inc(a:Wt m A)(h:m<=n):Wt n A:=fun j i b=>(a j i b).trans h
lemma add(a:Wt m A)(b:Wt m B):Wt m (A+B):=by
 intro j i h
 rw[coeff_add,coeff_add] at h
 by_cases v:(A.coeff j).coeff i=0
 ·exact b j i (fun u=>h (by rw[v,u,zero_add]))
 exact a j i v
lemma sub(a:Wt m A)(b:Wt m B):Wt m (A-B):=by
 intro j i h
 rw[coeff_sub,coeff_sub] at h
 by_cases v:(A.coeff j).coeff i=0
 ·exact b j i (fun u=>h (by rw[v,u,sub_self]))
 exact a j i v
lemma mul(a:Wt m A)(b:Wt n B):Wt (m+n) (A*B):=by
 intro j i h
 rw[coeff_mul,finsetSum_coeff] at h
 obtain⟨⟨u,v⟩,uv,d⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 rw[coeff_mul] at d
 obtain⟨⟨r,t⟩,rt,g⟩:=Finset.exists_ne_zero_of_sum_ne_zero d
 have e:u+v=j:=Finset.mem_antidiagonal.mp uv
 have f:r+t=i:=Finset.mem_antidiagonal.mp rt
 have k:=a u r (left_ne_zero_of_mul g)
 have z:=b v t (right_ne_zero_of_mul g)
 omega
lemma cons(p:F[X]):Wt (64*p.natDegree) (C p):=by
 intro j i h
 by_cases u:j=0
 ·subst j;rw[coeff_C_zero] at h
  have:=le_natDegree_of_ne_zero h;omega
 simp[coeff_C,u] at h
lemma coeff(a:Wt m A){j:ℕ}(h:A.coeff j≠0):64*(A.coeff j).natDegree+32*j<=m:=
 a j _ (leadingCoeff_ne_zero.mpr h)
end Wt
def Slot(l:F[X])(m:ℕ)(p:F[X]):Prop:=
 ∃A:F[X][X],Monic A/\A.natDegree=m/\Wt (32*m) A/\eval₂ φ l A=p
namespace Slot
variable {m n:ℕ}{p q:F[X]}
lemma span(a:Slot l m p):Span l m p:=by
 obtain⟨A,_,da,_,rfl⟩:=a;exact⟨A,da.le,rfl⟩
lemma mul(a:Slot l m p)(b:Slot l n q):Slot l (m+n) (p*q):=by
 obtain⟨A,ma,da,wa,rfl⟩:=a;obtain⟨B,mb,db,wb,rfl⟩:=b
 refine⟨A*B,ma.mul mb,by rw[natDegree_mul ma.ne_zero mb.ne_zero,da,db],?_,eval₂_mul _ _⟩
 exact(wa.mul wb).inc oT
lemma trim(a:Slot l m p){B:F[X][X]}(db:B.natDegree<m)(b:Wt (32*m) B):
 Slot l m (p-eval₂ φ l B):=by
 obtain⟨A,ma,da,wa,rfl⟩:=a
 rw[<-da] at db
 exact⟨A-B,ma.sub_of_left (degree_lt_degree db),by rw[natDegree_sub_eq_left_of_natDegree_lt db,da],
  wa.sub b,eval₂_sub _⟩
lemma bv9[PerfectRing F 2](a:Slot l m p)(b:Slot l n q)(f:n<m)(k:F):
 Slot l m (p-C k*q):=by
 let z:=((frobeniusEquiv F 2).symm^[6]) k
 have c:z^64=k:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 k 6
 obtain⟨B,mb,db,wb,rfl⟩:=b
 by_cases d:z=0
 ·rw[d,zero_pow oQ] at c;rw[<-c,map_zero,zero_mul,sub_zero];exact a
 have e:C (C z)≠(0:F[X][X]):=C_ne_zero.mpr (C_ne_zero.mpr d)
 have h:=a.trim (B:=C (C z)*B) (by rw[natDegree_mul e mb.ne_zero,natDegree_C,db];omega)
   (((Wt.cons (C z)).mul wb).inc (by rw[natDegree_C];omega))
 rwa[eval₂_mul,eval₂_C,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-map_pow,c] at h
lemma lx(l:F[X]):Slot l 1 l:=by
 refine⟨Polynomial.X,monic_X,natDegree_X,?_,eval₂_X _ _⟩
 intro j i h
 simp only[coeff_X] at h;split at h
 ·rename_i a;subst j;have:=le_natDegree_of_ne_zero h;rw[natDegree_one] at this;omega
 simp at h
lemma unit(l:F[X]):Slot l 0 1:=by
 refine⟨1,monic_one,natDegree_one,?_,eval₂_one _ _⟩
 rw[<-map_one (C:F[X] →+* F[X][X])];exact(Wt.cons 1).inc (by simp)
end Slot
variable [PerfectRing F 2]
namespace Basis
variable (s:Basis l y)
include s
lemma ts:Slot l 2 s.t:=by
 have h:=((Slot.lx l).mul (Slot.lx l)).bv9 (Slot.lx l) oQ s.β
 have a:=h.trim (B:=C s.q) (by rw[natDegree_C];decide) ((Wt.cons s.q).inc (by have:=s.dq;omega))
 rw[eval₂_C,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-pow_two,s.low] at a
 convert a using 1
 ring
lemma zs:Slot l 4 s.z:=by
 have h:=((s.ts.mul s.ts).bv9 s.ts oQ s.b).bv9 (Slot.lx l) oQ s.a
 rw[<-pow_two,s.mid,add_sub_cancel_right,add_sub_cancel_right] at h
 exact h
end Basis
def Pb(l:F[X])(m:ℕ)(p:F[X]):Prop:=∃a b,Span l 7 a/\b.natDegree<=m/\p=a+b
namespace Pb
variable {p q:F[X]}{m n:ℕ}
lemma aLc(a:Span l n p)(b:n<=7):Pb l m p:=
 ⟨_,0,a.inc b,by simp,by simp⟩
lemma add(a:Pb l m p)(b:Pb l m q):Pb l m (p+q):=by
 obtain⟨u,v,hu,hv,rfl⟩:=a;obtain⟨r,t,hr,ht,rfl⟩:=b
 exact⟨u+r,v+t,(hu.add hr).inc le_rfl,(natDegree_add_le _ _).trans (max_le hv ht),by ring⟩
lemma sc(a:Pb l m p)(k:F):Pb l m (C k*p):=by
 obtain⟨u,v,hu,hv,rfl⟩:=a
 exact⟨_,_,hu.sc k,(natDegree_C_mul_le k v).trans hv,mul_add ..⟩
lemma block(a:Pb l m p)(r:F[X]){d:ℕ}(b:64*r.natDegree+m<=d):Pb l d (r^64*p):=by
 obtain⟨u,v,hu,hv,rfl⟩:=a
 refine⟨_,r^64*v,((Span.block l r).mul hu).inc oQ,natDegree_mul_le.trans ?_,mul_add ..⟩
 rw[natDegree_pow];omega
end Pb
def idx(i:ℕ):ℕ:=i%2*32+i/2%2*16+i/4%2*8
lemma iWv{i j:ℕ}(a:i<=7)(b:j<=7)(d:idx i=idx j):i=j:=by interval_cases i<;>interval_cases j<;>norm_num[idx] at *
lemma iGk{i:ℕ}(a:i<=7):idx i<64:=by unfold idx;omega
namespace Basis
variable (s:Basis l y)
include s
lemma zz{p:F[X]}{m d:ℕ}(a:Span l m p)(e:m<=3)(b:4+p.natDegree<=d):
 Pb l d (s.z*(p*s.z)):=by
 refine⟨_,s.u*p,((((s.ts.span.sc s.c).add (s.zs.span.sc s.d)).mul a).inc oT),
  natDegree_mul_le.trans ((Nat.add_le_add_right s.du _).trans b),?_⟩
 linear_combination p*s.top
lemma ttZ:∃P,Span l 6 P/\s.t*(s.t*s.z)=P+s.u:=by
 refine⟨_,(((s.ts.span.sc s.c).add (s.zs.span.sc s.d)).add
    ((((Span.lx l).sc s.a).add (s.ts.span.sc s.b)).mul s.zs.span)).inc oQ,?_⟩
 linear_combination s.z*s.mid+s.top
lemma llZ:Pb l 56 (l*((l*s.t)*s.z)):=by
 obtain⟨P,hp,ee⟩:=s.ttZ
 refine⟨_,s.u,(hp.add (((((Span.lx l).sc s.β).add (Span.block l s.q)).mul
  s.ts.span).mul s.zs.span)).inc oQ,s.du.trans oQ,?_⟩
 linear_combination (s.t*s.z)*s.low+ee
lemma txZ:Pb l 56 (s.t*((l*s.t)*s.z)):=by
 obtain⟨P,hp,ee⟩:=s.ttZ
 refine⟨_,l*s.u,((Span.lx l).mul hp).inc le_rfl,natDegree_mul_le.trans ?_,?_⟩
 ·rw[s.dl];have:=s.du;omega
 linear_combination l*ee
lemma combine{p:F[X]}{m:ℕ}(a:Pb l m (l*p))(b:Pb l m (s.t*p))(c:Pb l m (s.z*p)):
 Pb l m ((y-s.r)*p):=by
 have d:=congrArg (fun t=>t-s.r) s.high
 rw[add_sub_cancel_right] at d
 rw[d,add_mul,add_mul,mul_assoc,mul_assoc (C s.f),mul_assoc (C s.g)]
 exact((a.sc s.e).add (b.sc s.f)).add (c.sc s.g)
lemma coord(i:ℕ)(o:i<=7):
 ∃p,Slot l i p/\p≠0/\p.natDegree=idx i/\Pb l (idx i) ((y-s.r)*p):=by
 have m {p:F[X]}{i:ℕ}(h:p.natDegree=i)(u:0 < i):p≠0:=by intro e;rw[e,natDegree_zero] at h;omega
 have f:=m s.dl oQ
 have g:=m s.dt oQ
 have k:=m s.dz oQ
 have c:=s.ts
 have j:=s.zs
 have b:=Slot.lx l
 have n:=Slot.unit l
 interval_cases i
 ·have a:=n
  refine⟨_,a,one_ne_zero,by simp only[natDegree_one];rfl,s.combine ?_ ?_ ?_⟩
  ·exact Pb.aLc (b.span.mul a.span) oQ
  ·exact Pb.aLc (c.span.mul a.span) oQ
  ·exact Pb.aLc (j.span.mul a.span) oQ
 ·have a:=b
  refine⟨_,a,f,by rw[s.dl];rfl,s.combine ?_ ?_ ?_⟩
  ·exact Pb.aLc (b.span.mul a.span) oQ
  ·exact Pb.aLc (c.span.mul a.span) oQ
  ·exact Pb.aLc (j.span.mul a.span) oQ
 ·have a:=c
  refine⟨_,a,g,by rw[s.dt];rfl,s.combine ?_ ?_ ?_⟩
  ·exact Pb.aLc (b.span.mul a.span) oQ
  ·exact Pb.aLc (c.span.mul a.span) oQ
  ·exact Pb.aLc (j.span.mul a.span) oQ
 ·have a:=(b.mul c)
  refine⟨_,a,(mul_ne_zero f g),by rw[natDegree_mul f g,s.dl,s.dt];rfl,s.combine ?_ ?_ ?_⟩
  ·exact Pb.aLc (b.span.mul a.span) oQ
  ·exact Pb.aLc (c.span.mul a.span) oQ
  ·exact Pb.aLc (j.span.mul a.span) oQ
 ·have a:=j
  refine⟨_,a,k,by rw[s.dz];rfl,s.combine ?_ ?_ ?_⟩
  ·exact Pb.aLc (b.span.mul a.span) oQ
  ·exact Pb.aLc (c.span.mul a.span) oQ
  ·simpa only[one_mul] using s.zz (d:=idx 4) n.span oQ (by rw[natDegree_one];decide)
 ·have a:=(b.mul j)
  refine⟨_,a,(mul_ne_zero f k),by rw[natDegree_mul f k,s.dl,s.dz];rfl,s.combine ?_ ?_ ?_⟩
  ·exact Pb.aLc (b.span.mul a.span) oQ
  ·exact Pb.aLc (c.span.mul a.span) oQ
  ·exact s.zz (d:=idx 5) b.span oQ (by rw[s.dl];decide)
 ·have a:=(c.mul j)
  refine⟨_,a,(mul_ne_zero g k),by rw[natDegree_mul g k,s.dt,s.dz];rfl,s.combine ?_ ?_ ?_⟩
  ·exact Pb.aLc (b.span.mul a.span) oQ
  ·obtain⟨P,hp,ee⟩:=s.ttZ;exact⟨_,_,hp.inc oQ,s.du.trans oQ,ee⟩
  ·exact s.zz (d:=idx 6) c.span oQ (by rw[s.dt];decide)
 ·have a:=((b.mul c).mul j)
  refine⟨_,a,(mul_ne_zero (mul_ne_zero f g) k),by rw[natDegree_mul (mul_ne_zero f g) k,natDegree_mul f g,s.dl,s.dt,s.dz];rfl,s.combine ?_ ?_ ?_⟩
  ·exact s.llZ
  ·exact s.txZ
  ·exact s.zz (d:=idx 7) (b.mul c).span oQ (by rw[natDegree_mul f g,s.dl,s.dt];decide)
end Basis
namespace Basis
variable (s:Basis l y)
include s
lemma slots{A:F[X][X]}(m:A≠0)(cap:A.natDegree<=7):
 let n:=eval₂ φ l A
 n≠0/\(∃i ≤A.natDegree,n.natDegree%64=idx i) /\
 Wt (n.natDegree+32*A.natDegree) A /\
 Pb l n.natDegree ((y-s.r)*n):=by
 generalize h:A.natDegree=v at cap ⊢
 induction v using Nat.strong_induction_on generalizing A with
 | ind v ih=>
  intro n
  obtain⟨p,⟨P,mp,dp,wp,ep⟩,pn,pd,cp⟩:=s.coord v cap
  let c:=A.leadingCoeff
  have k:c≠0:=leadingCoeff_ne_zero.mpr m
  let Q:=C c*P
  let R:=A-Q
  let w:=c^64*p
  have O:w≠0:=mul_ne_zero (pow_ne_zero _ k) pn
  have D:w.natDegree=64*c.natDegree+idx v:=by
   unfold w;rw[natDegree_mul (pow_ne_zero _ k) pn,natDegree_pow,pd]
  have x:w.natDegree%64=idx v:=by rw[D];have:=iGk cap;omega
  have N:Q≠0:=mul_ne_zero (C_ne_zero.mpr k) mp.ne_zero
  have J:Q.natDegree=v:=by
   unfold Q;rw[natDegree_mul (C_ne_zero.mpr k) mp.ne_zero,natDegree_C,dp,zero_add]
  have G:Wt (w.natDegree+32*v) Q:=by
   exact((Wt.cons c).mul wp).inc oT
  have I:eval₂ φ l Q=w:=by
   unfold Q;rw[eval₂_mul,ep,eval₂_C,iterateFrobenius_def];rfl
  have g:A=R+Q:=(sub_add_cancel A Q).symm
  have H:Pb l w.natDegree ((y-s.r)*w):=by
   unfold w at *
   rw[mul_left_comm]
   exact cp.block c D.ge
  by_cases r:R=0
  ·have e:A=Q:=by rw[r,zero_add] at g;exact g
   unfold n;rw[e,I]
   exact⟨O,⟨v,le_rfl,x⟩,G,H⟩
  have o:R.natDegree<v:=by
   rw[<-h]
   apply natDegree_lt_natDegree r
   apply degree_sub_lt_left _ m
   ·unfold Q;rw[leadingCoeff_mul,leadingCoeff_C,mp.leadingCoeff,mul_one]
   rw[degree_eq_natDegree m,degree_eq_natDegree N,h,J]
  let t:=eval₂ φ l R
  obtain⟨tn,⟨i,iv,ri⟩,tw,tc⟩:=ih _ o r rfl oT
  have E:n=t+w:=by unfold n;rw[g,eval₂_add,I]
  have M:t.natDegree≠w.natDegree:=by
   intro d
   have u:idx i=idx v:=ri.symm.trans ((congrArg (·%64) d).trans x)
   have K:=iWv (iv.trans (o.le.trans cap)) cap u
   omega
  have q:n.natDegree=max t.natDegree w.natDegree:=by rw[E,aJ9 M]
  have L:n≠0:=by intro z;rw[z,natDegree_zero] at q;omega
  refine⟨L,?_,?_,?_⟩
  ·obtain le|le:=le_total t.natDegree w.natDegree
   ·exact⟨v,le_rfl,by rw[q,max_eq_right le,x]⟩
   exact⟨i,iv.trans o.le,by rw[q,max_eq_left le];exact ri⟩
  ·change Wt (t.natDegree+32*R.natDegree) R at tw
   rw[g];exact(tw.inc oT).add (G.inc oT)
  have f {j:ℕ}{a:F[X]}(c:Pb l j a)(le:j<=n.natDegree):Pb l n.natDegree a:=by
   obtain⟨u,b,hu,hb,g⟩:=c
   exact⟨u,b,hu,hb.trans le,g⟩
  have B:=(f tc (show t.natDegree<=n.natDegree by omega)).add (f H oT)
  rw[<-mul_add,<-E] at B
  exact B
end Basis
namespace Basis
variable (s:Basis l y)
include s
lemma residue{p:F[X]}(h:Span l 7 p):p.natDegree%8=0:=by
 obtain⟨A,ha,rfl⟩:=h
 by_cases a:A=0
 ·simp[a]
 obtain⟨i,iv,ri⟩:=(s.slots a ha).2.1
 unfold idx at ri
 omega
lemma bM0{A B:F[X][X]}{p e:F[X]}(C:A≠0)(u:A.natDegree<=7)(db:B.natDegree<=7)
 (v:e≠0)(h:p*eval₂ φ l A=e*(y*eval₂ φ l A+eval₂ φ l B)):
 e.natDegree+4=p.natDegree \/ ∃i:ℕ,1<=i/\e.natDegree+8*i=p.natDegree:=by
 let n:=eval₂ φ l A
 let t:=eval₂ φ l B
 have I:Span l 7 n:=⟨_,u,rfl⟩
 have J:Span l 7 t:=⟨_,db,rfl⟩
 obtain⟨nn,_,_,U,V,hu,hv,rel⟩:=s.slots C u
 change (y-s.r)*n=U+V at rel
 have G:=s.residue I
 have E:=s.residue (hu.add J)
 have L:s.r≠0:=by intro z;have:=s.dr;rw[z,natDegree_zero] at this;omega
 have H:(s.r*n+V).natDegree=4+n.natDegree:=by
  have D:(s.r*n).natDegree=4+n.natDegree:=by rw[natDegree_mul L nn,s.dr]
  change V.natDegree<=n.natDegree at hv
  rw[natDegree_add_eq_left_of_natDegree_lt (show V.natDegree<(s.r*n).natDegree by omega),D]
 have q:y*n+t=s.r*n+V+(U+t):=by linear_combination rel
 have g:(y*n+t).natDegree=max (4+n.natDegree) (U+t).natDegree:=by
  rw[q,aJ9 oT,H]
 have w:y*n+t≠0:=by intro z;rw[z,natDegree_zero] at g;omega
 change p*n=e*(y*n+t) at h
 have K:p≠0:=left_ne_zero_of_mul (h.symm ▸ mul_ne_zero v w)
 have d:=congrArg Polynomial.natDegree h
 rw[natDegree_mul K nn,natDegree_mul v w] at d
 by_cases c:e.natDegree+4=p.natDegree
 ·exact Or.inl c
 have o:4+n.natDegree<=(U+t).natDegree:=by
  by_contra! f
  rw[g,max_eq_left f.le] at d
  exact c (Nat.add_right_cancel (show e.natDegree+4+n.natDegree=p.natDegree+n.natDegree by rw[add_assoc];exact d.symm))
 rw[g,max_eq_right o] at d
 obtain⟨a,ha⟩:=Nat.dvd_of_mod_eq_zero G
 obtain⟨b,hb⟩:=Nat.dvd_of_mod_eq_zero E
 have j:n.natDegree=8*a:=ha
 have m:(U+t).natDegree=8*b:=hb
 rw[j,m] at d o
 have x:a<=b:=by omega
 obtain⟨k,e⟩:=Nat.exists_eq_add_of_le x
 rw[e,Nat.mul_add] at d o
 exact Or.inr ⟨k,by omega,by omega⟩
end Basis
local notation "ι" => (algebraMap F[X] (RatFunc F))
def form(A:F[X][X])(p e:F[X])(j:ℕ):F[X]:=
 A.coeff j*p^j*e^(A.natDegree-j)
def hom(A:F[X][X])(p e:F[X]):F[X]:=
 ∑j∈Finset.range (A.natDegree+1),form A p e j
lemma hom_eq(A:F[X][X]){p e:F[X]}(b:e≠0):
 ι (hom A p e)=eval₂ ι (ι p/ι e) A*ι e^A.natDegree:=by
 have a:ι e≠0:=fun z=>b ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 unfold hom form
 rw[map_sum,eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j c
 have d:j<=A.natDegree:=by simpa using Finset.mem_range.mp c
 rw[map_mul,map_mul,map_pow,map_pow,div_pow,div_eq_mul_inv,pow_sub₀ _ a d]<;>ring
lemma homogenize{A B:F[X][X]}{p e h:F[X]}(b:e≠0)
 (a:eval₂ ι (ι p/ι e) A*ι h=eval₂ ι (ι p/ι e) B):
 hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree:=by
 apply IsFractionRing.injective F[X] (RatFunc F)
 rw[map_mul,map_mul,map_mul,map_pow,map_pow,hom_eq A b,hom_eq B b,<-a]
 ring
lemma first{A B:F[X][X]}{p e h:F[X]}(f:e≠0)(d:IsCoprime e p)
 (j:A.natDegree<B.natDegree)
 (a:hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree):
 e∣B.leadingCoeff:=by
 have b:e∣hom B p e:=by
  obtain⟨k,hk⟩:=Nat.exists_eq_add_of_lt j
  rw[hk,pow_succ,pow_add] at a
  refine⟨hom A p e*h*e^k,mul_right_cancel₀ (pow_ne_zero A.natDegree f) ?_⟩
  linear_combination -a
 unfold hom at b
 rw[Finset.sum_range_succ] at b
 have l:e∣∑i∈Finset.range B.natDegree,form B p e i:=by
  apply Finset.dvd_sum;intro i g
  exact dvd_mul_of_dvd_right (dvd_pow_self e (by have:=Finset.mem_range.mp g;omega)) _
 have c:=(dvd_add_right l).mp b
 rw[form,tsub_self,pow_zero,mul_one,coeff_natDegree] at c
 exact d.pow_right.dvd_of_dvd_mul_right c
lemma f1O{A:F[X][X]}{p e:F[X]}{d j:ℕ}(a:p.natDegree=e.natDegree+d)
 (b:j<=A.natDegree):
 (form A p e j).natDegree<=(A.coeff j).natDegree+A.natDegree*e.natDegree+j*d:=by
 apply natDegree_mul_le.trans
 apply(Nat.add_le_add natDegree_mul_le (le_refl _)).trans
 rw[natDegree_pow,natDegree_pow,a,Nat.sub_mul,Nat.mul_add]
 have:=Nat.mul_le_mul_right e.natDegree b
 omega
lemma i6e{A:F[X][X]}{p e:F[X]}{d m:ℕ}(b:p.natDegree=e.natDegree+d)
 (c:∀i,(A.coeff i).natDegree<=m):
 (hom A p e).natDegree<=m+A.natDegree*e.natDegree+A.natDegree*d:=by
 apply natDegree_sum_le_of_forall_le
 intro j f
 have a:j<=A.natDegree:=by simpa using Finset.mem_range.mp f
 exact(f1O b a).trans (Nat.add_le_add (Nat.add_le_add_right (c j) _) (Nat.mul_le_mul_right _ a))
lemma gbV{A:F[X][X]}{p e:F[X]}{d:ℕ}(l:p.natDegree=e.natDegree+d)
 (k:A≠0)(o:p≠0)
 (cap:∀i,i<A.natDegree->(A.coeff i).natDegree<(A.natDegree-i)*d):
 hom A p e≠0/\(hom A p e).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
 unfold hom
 rw[Finset.sum_range_succ,show form A p e A.natDegree=A.leadingCoeff*p^A.natDegree by simp[form]]
 have n:=mul_ne_zero (leadingCoeff_ne_zero.mpr k) (pow_ne_zero A.natDegree o)
 have b:(A.leadingCoeff*p^A.natDegree).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
  rw[natDegree_mul (leadingCoeff_ne_zero.mpr k) (pow_ne_zero _ o),natDegree_pow,l];ring
 by_cases g:A.natDegree=0
 ·rw[g,Finset.range_zero,Finset.sum_empty,zero_add]
  rw[g] at n b
  exact⟨n,b⟩
 have a:(∑j∈Finset.range A.natDegree,form A p e j).natDegree<(A.leadingCoeff*p^A.natDegree).natDegree:=by
  have f:=cap 0 oT
  rw[tsub_zero] at f
  apply lt_of_le_of_lt _ (show (A.leadingCoeff*p^A.natDegree).natDegree-1<(A.leadingCoeff*p^A.natDegree).natDegree by omega)
  apply natDegree_sum_le_of_forall_le
  intro i q
  have m:=Finset.mem_range.mp q
  have c:=cap i m
  rw[Nat.sub_mul] at c
  apply(f1O l m.le).trans;omega
 rw[natDegree_add_eq_right_of_natDegree_lt a]
 exact⟨by intro e;have h:=natDegree_add_eq_right_of_natDegree_lt a;rw[e,natDegree_zero] at h;omega,b⟩
def Range(c n:ℕ):Prop:=(n=4/\c<=170)\/(n=5/\c<=129)\/(n=6/\c<=101)\/(n=7/\c<=81)
lemma jUd{c n m M r a b e:ℕ}(d:Range c n)
 (f:a<=n)(g:b<=n)(o:e+4<=c)
 (k:M<=(a+b)*m)(l:r=e+M)
 (h:64*m<=max (r+32*a) (max (c+M) (32+r)+32*b)):
 m<=6/\r+32<256:=by
 have j:=k.trans (Nat.mul_le_mul_right m (Nat.add_le_add f g))
 unfold Range at d
 rcases d with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩<;>norm_num at j<;>omega
lemma delta{a b d m q:ℕ}(db:b<=7)(g:4<=d)(o:d<=170)
 (e:d=4\/∃i:ℕ,1<=i/\8*i=d)(l:m<=6)(n:q<=6)
 (c:m+a*d+512=q+b*d):b=a+4/\d=128:=by
 have f:a<=b:=by
  by_contra! u
  have:=Nat.mul_le_mul_right d u.le;omega
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le f
 rw[add_mul] at c
 have j:k<=7:=by omega
 interval_cases k<;>rcases e with rfl|⟨i,_,h⟩<;>omega
lemma aao{c n m M a b e:ℕ}(d:Range c n)(g:b<=n)
 (k:c=e+128)(f:b=a+4)(j:e<=m)
 (o:M<=(a+b)*m)
 (h:64*m<=max (e+M+32*a) (max (c+M) (32+(e+M))+32*b)):
 a<=1/\e+M<32:=by
 unfold Range at d
 have l:a<=1:=by omega
 interval_cases a<;>subst b<;>omega
lemma gzz{A:F[X][X]}{d:ℕ}(h:Wt d A):
 64*agy 0 A<=d:=by
 have b:agy 0 A<=d/64:=by
  rw[urH]
  intro j i a
  have:=h j i a;omega
 omega
lemma bAS{A:F[X][X]}{d:ℕ}(h:agy 0 A<=d)(j:ℕ):(A.coeff j).natDegree<=d:=by
 by_cases z:A.coeff j=0
 ·simp[z]
 have q:=(urH 0 d A).mp h j _ (leadingCoeff_ne_zero.mpr z)
 simpa using q
lemma i1s{A:F[X][X]}{r:ℕ}(h:Wt (r+32*A.natDegree) A)
 (c:r+32<256)(m:agy 0 A<=6){d:ℕ}(b:4<=d):
 ∀j,j<A.natDegree->(A.coeff j).natDegree<(A.natDegree-j)*d:=by
 intro j e
 have u:=Nat.mul_le_mul_left (A.natDegree-j) b
 have z:=bAS m j
 by_cases a:A.coeff j=0
 ·rw[a,natDegree_zero];omega
 have:=h.coeff a;omega
lemma jem{A:F[X][X]}{l:F[X]}(a:A.natDegree<=1)(j:A≠0)
 (b:l.natDegree=32)
 (h:Wt ((eval₂ φ l A).natDegree+32*A.natDegree) A)
 (c:(eval₂ φ l A).natDegree<32):
 A.natDegree=0/\(eval₂ φ l A).natDegree=0:=by
 have f:(A.coeff 0).natDegree=0:=by
  by_cases z:A.coeff 0=0
  ·simp[z]
  have:=h.coeff z;omega
 by_cases v:A.natDegree=0
 ·refine⟨v,?_⟩
  rw[eq_C_of_natDegree_eq_zero v,eval₂_C,iterateFrobenius_def,natDegree_pow,f,mul_zero]
 have n:A.natDegree=1:=by omega
 have g:A.coeff 1≠0:=by rw[<-n];exact leadingCoeff_ne_zero.mpr j
 have e:l≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 rw[eval₂_eq_sum_range,n] at c
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one,iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at c
 have d:((A.coeff 0)^64).natDegree<((A.coeff 1)^64*l).natDegree:=by
  rw[natDegree_pow,f,natDegree_mul (pow_ne_zero _ g) e,b];omega
 rw[natDegree_add_eq_right_of_natDegree_lt d,natDegree_mul (pow_ne_zero _ g) e,b] at c
 omega
lemma i88{A B:F[X][X]}{p e h:F[X]}{d:ℕ}(c:e≠0)
 (g:h.natDegree=512)(b:hom A p e≠0)
 (a:hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree)
 (j:(hom A p e).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d):
 A.leadingCoeff.natDegree+A.natDegree*d+512+B.natDegree*e.natDegree=(hom B p e).natDegree:=by
 have f:h≠0:=by intro z;rw[z,natDegree_zero] at g;omega
 have k:hom B p e≠0:=left_ne_zero_of_mul (a ▸ mul_ne_zero (mul_ne_zero b f) (pow_ne_zero _ c))
 have l:=congrArg Polynomial.natDegree a
 rw[natDegree_mul (mul_ne_zero b f) (pow_ne_zero _ c),natDegree_mul b f,natDegree_mul k (pow_ne_zero _ c),
  natDegree_pow,natDegree_pow,j,g] at l
 omega
lemma jci[IsAlgClosed F](η:BF64 →+* F)
 {A B:F[X][X]}{p e:F[X]}{n:ℕ}
 (o:Range (max p.natDegree e.natDegree) n)
 (f:A≠0)(w:B≠0)(co:IsRelPrime A B)
 (R:A.natDegree<=n)(db:B.natDegree<=n)
 (g:e≠0)(P:IsCoprime e p)
 (I:eval₂ ι (ι p/ι e) A*ι (linear η aph)=eval₂ ι (ι p/ι e) B)
 (b:p*eval₂ φ (linear η ueg) A=e*(linear η akR*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):
 A.natDegree=0/\A.leadingCoeff.natDegree=0/\B.natDegree=4/\p.natDegree=128/\e.natDegree=0 /\
 Wt 256 B:=by
 let l:=linear η ueg
 let y:=linear η akR
 let s:=basis η
 let N:=eval₂ φ l A
 let T:=eval₂ φ l B
 let m:=max (agy 0 A) (agy 0 B)
 have D:agy 0 A<=m:=le_max_left _ _
 have E:agy 0 B<=m:=le_max_right _ _
 have W:n<=7:=by unfold Range at o;omega
 have x:=R.trans W
 have q:=db.trans W
 have nz:=(s.slots f x).1
 have v:=(s.slots f x).2.2.1
 have L:=(s.slots w q).2.2.1
 change Wt (N.natDegree+32*A.natDegree) A at v
 change Wt (T.natDegree+32*B.natDegree) B at L
 have bM0:=s.bM0 f x q g b
 have S:e.natDegree+4<=p.natDegree:=by rcases bM0 with h|⟨i,_,_⟩<;>omega
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at S;omega
 rw[max_eq_left (by omega:p.natDegree>=e.natDegree)] at o
 change p*N=e*(y*N+T) at b
 obtain⟨M,em⟩:=P.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,b⟩)
 have V:M≠0:=by intro z;rw[z,mul_zero] at em;exact nz em
 have wm:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ g
  rw[em] at b
  linear_combination -b
 have c:N.natDegree=e.natDegree+M.natDegree:=by rw[em,natDegree_mul g V]
 obtain⟨k,kn,dk⟩:=u1v η
 have U:M.natDegree<=(A.natDegree+B.natDegree)*m:=
  height f w co x q D E dk kn V (by change M∣N;rw[em];exact dvd_mul_left ..)
   (by change M∣T;rw[wm];exact dvd_mul_left ..)
 have u:T.natDegree<=max (p.natDegree+M.natDegree) (32+N.natDegree):=by
  have eq:T=p*M-y*N:=by rw[em,wm];ring
  rw[eq]
  have dy:y.natDegree=32:=(unt η).dy
  exact(natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le (natDegree_mul_le.trans (by rw[dy])))
 have G:64*m<=max (N.natDegree+32*A.natDegree) (max (p.natDegree+M.natDegree) (32+N.natDegree)+32*B.natDegree):=by
  have aa:=gzz v;have O:=gzz L
  unfold m
  obtain r|r:=le_total (agy 0 A) (agy 0 B)
  ·rw[max_eq_right r]
   exact le_max_of_le_right (O.trans (Nat.add_le_add_right u _))
  rw[max_eq_left r];exact le_max_of_le_left aa
 obtain⟨m6,small⟩:=jUd o R db S U c G
 let d:=p.natDegree-e.natDegree
 have C:p.natDegree=e.natDegree+d:=by unfold d;omega
 have Q:4<=d:=by omega
 have dv:d=4\/∃i:ℕ,1<=i/\8*i=d:=by
  rcases bM0 with j|⟨i,ij,h⟩
  ·exact Or.inl oT
  ·exact Or.inr ⟨i,ij,by omega⟩
 have ub:d<=170:=by clear*-o C;unfold Range at o;omega
 have t:=homogenize g I
 obtain⟨ag,ad⟩:=gbV C f pn (i1s v small (D.trans m6) Q)
 have hd:=i88 g (bHJ η) ag t ad
 have J:=E.trans m6
 have O:=i6e C (bAS J)
 have dg:64<d:=by
  by_contra! r
  have:=Nat.mul_le_mul q r;omega
 have lg:∀j,j<B.natDegree->(B.coeff j).natDegree<(B.natDegree-j)*d:=by
  intro j hj
  have:=Nat.mul_le_mul_right d (show 1<=B.natDegree-j by omega)
  have:=bAS J j;omega
 obtain⟨bg,bd⟩:=gbV C w pn lg
 have ma:A.leadingCoeff.natDegree<=6:=bAS (D.trans m6) _
 have K:B.leadingCoeff.natDegree<=6:=bAS J _
 obtain⟨ba,dd⟩:=delta (a:=A.natDegree) q Q ub dv ma K oT
 have ee:e.natDegree<=m:=by
  exact(natDegree_le_of_dvd (first g P oT t) (leadingCoeff_ne_zero.mpr w)).trans (bAS E _)
 rw[c] at G
 obtain⟨a1,n32⟩:=aao o db oT ba ee U G
 obtain⟨a0,n0⟩:=jem a1 f s.dl v (c.trans_lt n32)
 change N.natDegree=0 at n0
 have H:=v.coeff (leadingCoeff_ne_zero.mpr f)
 change 64*A.leadingCoeff.natDegree+32*A.natDegree<=_ at H
 exact⟨a0,by omega,by omega,by omega,by omega,L.inc oT⟩
lemma f3r{l y:F[X]}(s:Shape l y)(a b c:F[X]):
 let w:=a^64*l^2+b^64*l+c^64
 (a≠0->64*a.natDegree+16<=w.natDegree) /\
 (w.natDegree<=128->a.natDegree<=1/\b.natDegree<=1):=by
 intro w
 let B:=C s.β*a^64+b^64
 let G:=a^64*s.q+c^64
 have d:Block (a^64):=⟨a,rfl⟩
 have m:Block B:=(d.sc _).add ⟨b,rfl⟩
 have o:Block G:=(d.mul s.dq).add ⟨c,rfl⟩
 have f:w=a^64*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain⟨ab,bb,_,_⟩:=u4i s d m o
 rw[<-f,natDegree_pow] at ab
 rw[<-f] at bb
 have e:a≠0->64*a.natDegree+16<=w.natDegree:=fun n=>ab (pow_ne_zero _ n)
 refine⟨e,?_⟩
 intro h
 have j:a.natDegree<=1:=by
  by_cases z:a=0
  ·simp[z]
  have:=e z;omega
 have k:B.natDegree<=96:=by
  by_cases z:B=0
  ·simp[z]
  have:=bb z;omega
 have g:b^64=B-C s.β*a^64:=by unfold B;ring
 have p:64*b.natDegree<=96:=by
  rw[<-natDegree_pow,g]
  apply(natDegree_sub_le _ _).trans (max_le k _)
  apply(natDegree_C_mul_le _ _).trans;rw[natDegree_pow];omega
 exact⟨j,by omega⟩
lemma cxn(p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
lemma gN0{t:F[X]}(dt:t.natDegree=128):(derivative t).natDegree<=126:=by
 have d:=natDegree_derivative_le t
 by_contra! b
 have a:(derivative t).natDegree=127:=by omega
 have c:derivative t≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 have w:=(leadingCoeff_ne_zero.mpr c)
 rw[leadingCoeff,a,coeff_derivative] at w
 have q:(128:F)=0:=by
  rw[show (128:F)=64*2 by ring,CharTwo.two_eq_zero,mul_zero]
 exact w (by norm_num;rw[q];exact Or.inr rfl)
lemma f8Y{p:F[X]}(f:p.natDegree<=1)(z:derivative p=0):p.natDegree=0:=by
 by_contra! b
 have e:p.natDegree=1:=by omega
 have c:p≠0:=by intro d;rw[d,natDegree_zero] at e;omega
 have h:=(leadingCoeff_ne_zero.mpr c)
 rw[leadingCoeff,e] at h
 have u:=congrArg (fun a:F[X]=>a.coeff 0) z
 simp[coeff_derivative] at u;exact h u
lemma simple{p:F[X]}(d:p.natDegree=0):derivative p=0:=by rw[eq_C_of_natDegree_eq_zero d,derivative_C]
lemma jU4{t h a b c d g:F[X]}(dt:t.natDegree=128)(q:h.natDegree=512)
 (db:b.natDegree<=2)(o:c.natDegree<=3)(p:d.natDegree<=3)(dg:g.natDegree<=4)
 (k:h=a*t^4+b*t^3+c*t^2+d*t+g):a.natDegree=0:=by
 by_cases l:a=0
 ·simp[l]
 have n:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have s:(a*t^4).natDegree=a.natDegree+512:=by rw[natDegree_mul l (pow_ne_zero _ n),natDegree_pow,dt]
 have r:(b*t^3+c*t^2+d*t+g).natDegree<=386:=by
  have e:(b*t^3).natDegree<=386:=natDegree_mul_le.trans (by rw[natDegree_pow,dt];omega)
  have f:(c*t^2).natDegree<=386:=natDegree_mul_le.trans (by rw[natDegree_pow,dt];omega)
  have j:(d*t).natDegree<=386:=natDegree_mul_le.trans oT
  exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le e f)) j)) (dg.trans oQ))
 have m:h=a*t^4+(b*t^3+c*t^2+d*t+g):=by rw[k];ring
 have v:=natDegree_add_eq_left_of_natDegree_lt (show (b*t^3+c*t^2+d*t+g).natDegree<(a*t^4).natDegree by omega)
 rw[<-m] at v
 omega
lemma jU3{l y t h a b c d g:F[X]}(s:Shape l y)
 (dt:t.natDegree=128)(v:(derivative h).natDegree=0)
 (D:(derivative l).natDegree=0)(H:derivative l≠0)(dy:(derivative y).natDegree=0)
 (C:a.natDegree=0)(N:c.natDegree<=3)(O:d.natDegree<=3)(dg:g.natDegree<=4)
 (n:h=a*t^4+b*t^3+c*t^2+d*t+g)
 (f:t=y+(a^64*l^4+b^64*l^3+c^64*l^2+d^64*l+g^64)):
 b=0:=by
 have o:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have r (p:F[X]):derivative (p^4)=0:=by rw[show p^4=(p^2)^2 by ring,cxn]
 have q (p:F[X]):derivative (p^3)=p^2*derivative p:=by
  rw[show p^3=p^2*p by ring,derivative_mul,cxn,zero_mul,zero_add]
 have e:derivative h=derivative b*t^3+(b*t^2*derivative t+
    (derivative c*t^2+derivative d*t+d*derivative t+derivative g)):=by
  rw[n];simp only[map_add,derivative_mul,cxn,q,r,simple C];ring
 have m:derivative t=derivative y+(b^64*l^2+d^64)*derivative l:=by
  conv=>lhs;rw[f]
  simp only[map_add,derivative_mul,cxn,q,r,u0E];ring
 by_contra j
 let u:=b^64*l^2+d^64
 have w:64*b.natDegree+16<=u.natDegree:=by
  simpa [u] using (f3r s b 0 d).1 j
 have J:u≠0:=by intro z;rw[z,natDegree_zero] at w;omega
 have E:(u*derivative l).natDegree=u.natDegree:=by rw[natDegree_mul J H,D,add_zero]
 have k:(derivative t).natDegree=u.natDegree:=by
  rw[m,natDegree_add_eq_right_of_natDegree_lt (show (derivative y).natDegree<(u*derivative l).natDegree by omega),E]
 have S:=gN0 dt
 have M:b.natDegree<=1:=by omega
 have I:derivative t≠0:=by intro z;rw[z,natDegree_zero] at k;omega
 let V:=derivative c*t^2+derivative d*t+d*derivative t+derivative g
 have T:V.natDegree<=258:=by
  have P:=natDegree_derivative_le c
  have Q:=natDegree_derivative_le d
  have R:=natDegree_derivative_le g
  have A:(derivative c*t^2).natDegree<=258:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have B:(derivative d*t).natDegree<=258:=natDegree_mul_le.trans oT
  have G:(d*derivative t).natDegree<=258:=natDegree_mul_le.trans oT
  exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le ((natDegree_add_le _ _).trans (max_le A B)) G)) oT)
 have L:(b*t^2*derivative t).natDegree=b.natDegree+256+(derivative t).natDegree:=by
  rw[natDegree_mul (mul_ne_zero j (pow_ne_zero _ o)) I,natDegree_mul j (pow_ne_zero _ o),natDegree_pow,dt]
 have x:(b*t^2*derivative t+V).natDegree=(b*t^2*derivative t).natDegree:=
  natDegree_add_eq_left_of_natDegree_lt oT
 change derivative h=_+(b*t^2*derivative t+V) at e
 by_cases z:derivative b=0
 ·rw[z,zero_mul,zero_add] at e;rw[e] at v;omega
 have K:(derivative b*t^3).natDegree=(derivative b).natDegree+384:=by
  rw[natDegree_mul z (pow_ne_zero _ o),natDegree_pow,dt]
 rw[e,natDegree_add_eq_left_of_natDegree_lt oT] at v
 omega
lemma jU2{l y t h a c d g:F[X]}(s:Shape l y)
 (dt:t.natDegree=128)(n:(derivative h).natDegree=0)
 (k:a.natDegree=0)(dg:g.natDegree<=4)
 (j:h=a*t^4+c*t^2+d*t+g)
 (f:t=y+(a^64*l^4+c^64*l^2+d^64*l+g^64)):
 c.natDegree=0/\d.natDegree=0:=by
 have o:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have v:(c^64*l^2+d^64*l+g^64).natDegree<=128:=by
  have e:c^64*l^2+d^64*l+g^64=t-y-a^64*l^4:=by rw[f];ring
  rw[e]
  apply(natDegree_sub_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le dt.le (s.dy.trans_le oQ))) ?_
  apply natDegree_mul_le.trans;rw[natDegree_pow,natDegree_pow,k,s.dl]
 obtain⟨c1,d1⟩:=(f3r s c d g).2 v
 have r (p:F[X]):derivative (p^4)=0:=by rw[show p^4=(p^2)^2 by ring,cxn]
 have b:derivative h=derivative c*t^2+(derivative d*t+(d*derivative t+derivative g)):=by
  rw[j];simp only[map_add,derivative_mul,cxn,r,simple k];ring
 have A:=gN0 dt
 have x:=natDegree_derivative_le g
 have u:(d*derivative t+derivative g).natDegree<=127:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
 have m:derivative c=0:=by
  by_contra z
  have B:=natDegree_derivative_le d
  have w:(derivative d*t+(d*derivative t+derivative g)).natDegree<=128:=
   (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) (u.trans oQ))
  have q:=natDegree_mul z (pow_ne_zero 2 o)
  rw[natDegree_pow,dt] at q
  rw[b,natDegree_add_eq_left_of_natDegree_lt oT] at n;omega
 rw[m,zero_mul,zero_add] at b
 refine⟨f8Y c1 m,f8Y d1 ?_⟩
 by_contra z
 have q:=natDegree_mul z o
 rw[b,natDegree_add_eq_left_of_natDegree_lt oT] at n;omega
lemma i9k{l y t h a c d g:F[X]}
 (e:h=a*t^4+c*t^2+d*t+g)
 (b:t=y+(a^64*l^4+c^64*l^2+d^64*l+g^64)):
 y+h^64=t+d^64*(l+t^64)+c^64*(l+t^64)^2+a^64*(l+t^64)^4:=by
 rw[e,b2l,b2l,b2l,mul_pow,mul_pow,mul_pow,CharTwo.add_sq]
 rw[show (l+t^64)^4=((l+t^64)^2)^2 by ring,CharTwo.add_sq,CharTwo.add_sq]
 linear_combination (norm:=(ring_nf;try simp[CharTwo.two_eq_zero])) -b
lemma drw(η:BF64 →+* F):
 linear η aou=linear η ueg+(linear η ujv)^64:=by
 have j:aou=plus ueg (Fq.shift 6 ujv):=by decide+kernel
 unfold linear;rw[j,afO,avk];rfl
def euU(η:BF64 →+* F):Prop:=∀ (U:F[X])(x y z:F),
 linear η aou=U+C x*U^64+C y*U^128+C z*U^256->U.natDegree<16384->False
lemma lri(η:BF64 →+* F)(n:euU η){t a b c d g:F[X]}
 (dt:t.natDegree=128)
 (db:b.natDegree<=2)(k:c.natDegree<=3)(m:d.natDegree<=3)(dg:g.natDegree<=4)
 (f:linear η aph=a*t^4+b*t^3+c*t^2+d*t+g)
 (e:t=linear η akR+(a^64*(linear η ueg)^4+b^64*(linear η ueg)^3+
  c^64*(linear η ueg)^2+d^64*linear η ueg+g^64)):False:=by
 have h:=jU4 dt (bHJ η) db k m dg f
 obtain⟨r,nr,dr⟩:=u1v η
 have j:=jU3 (unt η) dt (by rw[u0G,natDegree_C])
  (by rw[dr,natDegree_C]) (by rw[dr];exact C_ne_zero.mpr nr)
  (by rw[u0G,natDegree_C]) h k m dg f e
 rw[j,zero_mul,add_zero] at f
 rw[j,zero_pow oQ,zero_mul,add_zero] at e
 obtain⟨cz,dz⟩:=jU2 (unt η) dt (by rw[u0G,natDegree_C]) h dg f e
 obtain⟨u,ue⟩:=natDegree_eq_zero.mp h
 obtain⟨v,ve⟩:=natDegree_eq_zero.mp cz
 obtain⟨w,we⟩:=natDegree_eq_zero.mp dz
 let l:=linear η ueg
 let U:=l+t^64
 apply n U ((w^64)^64) ((v^64)^64) ((u^64)^64)
 ·rw[drw,bdT,i9k f e,<-ue,<-ve,<-we]
  change l+(t+(C w)^64*U+(C v)^64*U^2+(C u)^64*U^4)^64=_
  simp only[b2l,mul_pow,map_pow,<-pow_mul]
  rw[<-add_assoc,<-add_assoc,<-add_assoc]
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=32:=(unt η).dl
 rw[natDegree_pow,dl,dt];decide
lemma akD{A:F[X][X]}{x y:F[X]}(yn:y≠0)(g:IsCoprime y x)
 (h:agy 0 A<max x.natDegree y.natDegree)(b:A≠0):
 eval₂ ι (ι x/ι y) A≠0:=by
 let L:F[X][X]:=C y*Polynomial.X-C x
 have c:L.coeff 0= -x:=by simp[L]
 have e:L.coeff 1=y:=by simp[L]
 have n:L.IsPrimitive:=by
  rw[isPrimitive_iff_isUnit_of_C_dvd]
  intro d a
  rw[C_dvd_iff_dvd_coeff] at a
  exact g.isRelPrime (show d∣y by rw[<-e];exact a _) (show d∣x by simpa [c] using a 0)
 intro z
 have f:ι y≠0:=fun u=>yn ((IsFractionRing.injective F[X] (RatFunc F)) (u.trans (map_zero ι).symm))
 have j:L∣A:=by
  have k:Polynomial.X-C (ι x/ι y)∣A.map ι:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_map];exact z)
  apply n.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F)
  have l:L.map ι=C (ι y)*(Polynomial.X-C (ι x/ι y)):=by
   unfold L
   rw[Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.map_C,mul_sub,<-map_mul,mul_div_cancel₀ _ f]
  rw[l];exact(isUnit_C.mpr f.isUnit).mul_left_dvd.mpr k
 obtain⟨v,eq⟩:=j
 have m:L≠0:=by intro z;apply b;rw[eq,z,zero_mul]
 have q:v≠0:=by intro z;apply b;rw[eq,z,mul_zero]
 have o:=bAS (le_refl (agy 0 L)) 0
 have p:=bAS (le_refl (agy 0 L)) 1
 rw[c,natDegree_neg] at o;rw[e] at p
 rw[eq,cMz 0 m q] at h
 omega
lemma mjU[IsAlgClosed F](η:BF64 →+* F)(N:euU η)
 {A B:F[X][X]}{p e:F[X]}{n:ℕ}
 (O:Range (max p.natDegree e.natDegree) n)
 (s:A≠0)(E:B≠0)(G:IsRelPrime A B)
 (I:A.natDegree<=n)(db:B.natDegree<=n)
 (m:e≠0)(H:IsCoprime e p)
 (d:eval₂ ι (ι p/ι e) A*ι (linear η aph)=eval₂ ι (ι p/ι e) B)
 (b:p*eval₂ φ (linear η ueg) A=e*(linear η akR*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):False:=by
 obtain⟨a0,ca,b4,dp,de,wb⟩:=jci η O s E G I db m H d b
 obtain⟨u,ue⟩:=natDegree_eq_zero.mp de
 obtain⟨v,ve⟩:=natDegree_eq_zero.mp ca
 have x:u≠0:=by intro z;apply m;rw[<-ue,z,map_zero]
 have Q:v≠0:=by intro z;apply leadingCoeff_ne_zero.mpr s;rw[<-ve,z,map_zero]
 have h:A=C (C v):=by rw[ve,leadingCoeff,a0];exact eq_C_of_natDegree_eq_zero a0
 let t:=C u⁻¹*p
 let D:=C (C v⁻¹)*B
 have w:C u⁻¹*e=1:=by rw[<-ue,<-map_mul,inv_mul_cancel₀ x,map_one]
 have r:C (C v⁻¹)*A=1:=by rw[h,<-map_mul,<-map_mul,inv_mul_cancel₀ Q,map_one,map_one]
 have K:t.natDegree=128:=by
  unfold t;rw[natDegree_C_mul (inv_ne_zero x),dp]
 have S:Wt 256 D:=((Wt.cons (C v⁻¹)).mul wb).inc (by rw[natDegree_C])
 have J:D.natDegree<=4:=(natDegree_mul_le.trans (by rw[natDegree_C,b4,zero_add]))
 have c (j k:ℕ)(u:256<64*(k+1)+32*j):(D.coeff j).natDegree<=k:=by
  by_cases z:D.coeff j=0
  ·simp[z]
  have:=S.coeff z;omega
 have P:ι t=ι p/ι e:=by
  have o:ι e≠0:=fun z=>m ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
  rw[eq_div_iff o,<-map_mul]
  unfold t;rw[mul_right_comm,w,one_mul]
 have g:linear η aph=D.eval t:=by
  apply IsFractionRing.injective F[X] (RatFunc F)
  rw[<-eval₂_at_apply,P]
  unfold D
  rw[eval₂_mul,<-d,<-mul_assoc,<-eval₂_mul,r,eval₂_one,one_mul]
 have q:t=linear η akR+eval₂ φ (linear η ueg) D:=by
  let l:=linear η ueg
  let y:=linear η akR
  let L:=eval₂ φ l A
  let R:=eval₂ φ l B
  let V:=eval₂ φ l (C (C v⁻¹))
  have M:V*L=1:=by unfold V L;rw[<-eval₂_mul,r,eval₂_one]
  change p*L=e*(y*L+R) at b
  change t=y+eval₂ φ l D
  unfold D;rw[eval₂_mul]
  change t=y+V*R
  have f:t*L=y*L+R:=by
   unfold t;rw[mul_assoc,b,<-mul_assoc,w,one_mul]
  linear_combination V*f-(t-y)*M
 apply lri η N (a:=D.coeff 4) K (c 3 2 oQ) (c 2 3 oQ)
    (c 1 3 oQ) (c 0 4 oQ)
 ·rw[g,eval_eq_sum_range' (show D.natDegree<5 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one]
  ring
 rw[eval₂_eq_sum_range' φ (show D.natDegree<5 by omega)] at q
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,iterateFrobenius_def,
   show (2:ℕ)^6=64 by decide] at q
 linear_combination q
lemma cancelled[IsAlgClosed F](η:BF64 →+* F)(s:euU η)
 {A B:F[X][X]}{p e:F[X]}{n:ℕ}
 (t:Range (max p.natDegree e.natDegree) n)
 (g:A.natDegree<=n)(db:B.natDegree<=n)
 (o:e≠0)(m:IsCoprime e p)
 (c:eval₂ ι (ι p/ι e) A≠0)(d:eval₂ φ (linear η ueg) A≠0)
 (a:eval₂ ι (ι p/ι e) A*ι (linear η aph)=eval₂ ι (ι p/ι e) B)
 (b:p*eval₂ φ (linear η ueg) A=e*(linear η akR*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):False:=by
 have f:A≠0:=by intro z;rw[z,eval₂_zero] at c;exact c rfl
 have l:B≠0:=by
  intro z;rw[z,eval₂_zero] at a
  have q:ι (linear η aph)=0:=(mul_eq_zero.mp a).resolve_left c
  have r:linear η aph=0:=(IsFractionRing.injective F[X] (RatFunc F)) (q.trans (map_zero ι).symm)
  have:=bHJ η;rw[r,natDegree_zero] at this;omega
 obtain⟨P,Q,G,co,ga,gb⟩:=UniqueFactorizationMonoid.exists_reduced_factors A f B
 rw[<-ga] at g c d
 rw[<-gb] at db
 rw[<-ga,<-gb,eval₂_mul,eval₂_mul] at b a
 rw[eval₂_mul] at c d
 have h:G≠0:=by intro z;rw[z,zero_mul] at ga;exact f ga.symm
 have j:P≠0:=by intro z;rw[z,mul_zero] at ga;exact f ga.symm
 have k:Q≠0:=by intro z;rw[z,mul_zero] at gb;exact l gb.symm
 rw[natDegree_mul h j] at g;rw[natDegree_mul h k] at db
 apply mjU η s t j k co oT oT o m
 ·apply mul_left_cancel₀ (left_ne_zero_of_mul c)
  rw[<-mul_assoc];exact a
 apply mul_left_cancel₀ (left_ne_zero_of_mul d)
 linear_combination b
