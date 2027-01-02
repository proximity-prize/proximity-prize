import ProximityPrize.SubmissionBinaryLower.TollShape68
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.DC.ulB
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
open ul7
lemma iyx(F G:ContactPoly (Polynomial K))(S:Finset K)(W H e β:ℕ)
  (r:al8 F S H e β)
  (h:G.natDegree<=1860)(g:wdeg 1048575 G<=W+9300*e)
  (k:tG (F.resultant G 1 1860) 1048575<=W+1860*H)
  (z:K)(j:z∈S)(P:K[X])(b:P.natDegree<=1048575)
  (a:evalContact (ubu F z) P=0):
  (evalContact (ubu G z) P).natDegree<=W:=by
 by_cases zero:e=0
 ·rw[zero,mul_zero,add_zero] at g
  exact uy6 _ _ (by decide) _ _ b
   (urK.uzR _ _ _ g z)
 have f:0< e:=by omega
 have p:=r z j f
 have c:=ccT _ z _ _ k
 rw[aQ8] at c
 have d:=dzw _ _ _ _ b c
 obtain⟨hn,hd⟩:=eqB _ _ _ _ _ b f p.hn p.hd p.hc
 by_cases n:evalContact (ubu G z) P=0
 ·rw[n,natDegree_zero];exact Nat.zero_le _
 rw[uzM (ubu F z) (ubu G z) P 1860 p.slope (natDegree_map_le.trans h) a,
  natDegree_mul (pow_ne_zero _ hn) n,natDegree_pow,hd] at d
 omega
end
end ProximityPrize.SubmissionBinaryLower.DC.ulB
section UnitClearShape68
section
namespace ProximityPrize.SubmissionBinaryLower.DC.dgI
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
open ulB hiding height index Rows bF3 byJ bGc a1Y bF7 truncate bHj bF4 check row_zero bG5
section
def height(e extra k:ℕ):ℕ:=
 if k<=12149 then 4650*e else ((97945+extra-5*k)*e+4)/8
def index(E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows(e extra top:ℕ):=(Σk:Fin 19590,Fin (height e extra k))×Fin (top+1)
private def ant(e extra k:ℤ):=(2*(97949+extra)-5*(k-1))*k*e
lemma bF3(e extra:ℕ):
  2*(∑k∈Finset.range 19590,height e extra k)<=(147593790+1860*extra)*e:=by
 have p: ∑k∈Finset.range 12150,height e extra k=12150*(4650*e):=by
  calc
   _ = ∑ _k∈Finset.range 12150,4650*e:=by
     refine Finset.sum_congr rfl fun k b=>?_
     rw[Finset.mem_range] at b
     simp[height,show k<=12149 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 12150 19590,(height e extra k:ℤ)) <=
   ant e extra (19590:ℕ)-ant e extra (12150:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>ant e extra k) (show 12150<=19590 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k b=>?_
  rw[Finset.mem_Ico] at b
  have d:8*(height e extra k)<=(97945+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases c:e=0
   ·simp[c]
   omega
  have a:5*k<=97945+extra:=by omega
  zify [a] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 12150<=19590 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
lemma byJ(e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((147593790+1860*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (bF3 e extra)
lemma bGc(e extra E H k a:ℕ)
  (d:1048575*k<=E)
  (f:E< a+1048575*k)
  (c:(a+H*k)%2=0)
  (cap:a+1048575*k<=E+9300*e)
  (b:12149< k->4*(a+1048575*k)<=4*E+(97945+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 ·unfold height
  split
  ·omega
  specialize b (by omega)
  omega
 ·unfold index
  simp only
  omega
end
section
omit [CharP K 2]
def a1Y(h Q:K[X][X])(D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<1860 -> ∃(u:K[X])(P R:K[X][X])(B:ℕ),u≠0 /\
  C u*Q=h^(1860-L)*P+R/\P.natDegree<=12149+extra+4*L /\
  Cap D B R/\B+(L+1)*e<=u.natDegree+E+21449*e
lemma bF7(h Q:K[X][X])(w e H E k a extra:ℕ)
  (g:0< e)(c:cd1 Q w (w+e) k a)
  (p:h.coeff 0≠0)(o:(h.coeff 0).natDegree=H)(n:Cap (w+e) H h)
  (v:a1Y h Q (w+e) E e extra)
  (q:k<=19589)(cap:a+(w+e)*k<=E+21449*e):
  4*(a+w*k)<=4*E+(97945+extra-5*k)*e:=by
 let σ:=E+21449*e-(a+(w+e)*k)
 have j:k*e<=19589*e:=Nat.mul_le_mul_right _ q
 have A:σ+(a+w*k)+k*e=E+21449*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have t:k*e<=(12149+extra)*e+4*σ:=by
  by_cases m:1860*e<=σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have s:L<1860:=(Nat.div_lt_iff_lt_mul g).mpr (by omega)
  have y:L*e<=σ:=Nat.div_mul_le_self _ _
  have x:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self _)
  obtain⟨u,P,R,B,un,ea,pc,rc,rb⟩:=v L s
  have l:(h^(1860-L)).coeff 0=(h.coeff 0)^(1860-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have f:(h^(1860-L)).coeff 0≠0:=by
   rw[l]
   exact pow_ne_zero _ p
  have d:((h^(1860-L)).coeff 0).natDegree=(1860-L)*H:=by
   rw[l,natDegree_pow,o]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have r:=eje _ _ Q _ u _ _ _ B _ _ c f d (n.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (r.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 97945,add_mul 12149] at *
 omega
end
section
private def Part(h:K[X][X])(D s J B β L:ℕ)(Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<=J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private lemma cb8{h:K[X][X]}{D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private lemma cTV{h:K[X][X]}{D s J B β L:ℕ}
  {I:Type}{S:Finset I}{f:I->K[X][X]}
  (p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact cb8
 | @insert i S hn ih=>
  obtain⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
  obtain⟨P',R',eq',pd',rc'⟩:=ih (fun l a=>p l (Finset.mem_insert_of_mem a))
  refine⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
  rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private lemma ex4(D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[<- C_eq_natCast]
 apply Cap.const
 rw[<- C_eq_natCast,natDegree_C]
private lemma ex5(m:ℕ):(m:K[X][X]).natDegree=0:=by
 rw[<- C_eq_natCast,natDegree_C]
private lemma lowDegree{g δ A h:K[X][X]}{u:K[X]}{s j l L J β n:ℕ}
  (a:g.natDegree+j<=J)(e:δ.natDegree<=5+β)(d:A.natDegree<=1+β)
  (f:h.natDegree<=4)(k:j<=s)(m:l<=j)(o:l<=L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<=J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree<=
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ d))
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ e))
  exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[ex5,add_zero]
 refine(Nat.add_le_add b (natDegree_pow_le_of_le _ f)).trans ?_
 have βb:=Nat.mul_le_mul_right β k
 zify [m,o] at a βb ⊢
 linarith only[a,βb]
private lemma esm{W D B H U e s j l L:ℕ}
  (c:e<=D-1)(d:j<=s)(f:l<=j)(g:L< l)(a:B+j*(D-1)<=W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H <=
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e g
 zify [d,f,c] at b a ⊢
 linarith only[b,a]
private lemma esR{f h g:K[X][X]}{W D H e s j J β L:ℕ}
  (t:auR f h D H e β)
  (m:Cap D H h)(v:h.natDegree<=4)(p:e<=D-1)(b:j<=s)(B:L<=s)
  (r:g.natDegree+j<=J)(d:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<=W):
  Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have a:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel b]]
  ring
 rw[a,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply cTV
 intro l x
 have n:l<=j:=Nat.le_of_lt_succ (Finset.mem_range.mp x)
 by_cases y:l<=L
 ·refine⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    lowDegree r t.dd t.ad v b n y,Cap.zero⟩
  have o:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[o];ring
 ·by_cases k:g=0
  ·simp only[k,mul_zero,zero_mul];exact cb8
  have E:j*(D-1)<=W:=by
   have c:=d g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr k)
   omega
  have q:Cap D (W-j*(D-1)) g:=fun i w=>Nat.le_sub_of_add_le (d i w)
  refine⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul q).mul
   (((t.dc.pow l).mul ((t.ac.mul m).pow (j-l))).mul (ex4 D (j.choose l)))).mul (m.pow (s-j))
  exact z.mono (esm p b n (by omega) (by omega))
end
lemma truncate(F G:K[X][X][X])(W H e β:ℕ)
  (t:auR (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
  (f:Cap (1048575+e) H (F.coeff 1))(g:(F.coeff 1).natDegree<=4)
  (d:wdeg (1048575+e) G<=W+21449*e)
  (c:totalDegree G<=12149):
  a1Y (F.coeff 1) (F.resultant G 1 1860) (1048575+e) (W+1860*H) e (β*1860):=by
 intro L l
 let B:=W+21449*e+1860*H+1860*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 1860 12149 B β L
   (C (t.u^1860)*(F.resultant G 1 1860)):=by
  rw[unr,Finset.mul_sum]
  apply cTV
  intro j k
  by_cases a:G.coeff j=0
  ·simp only[a,zero_mul,mul_zero];exact cb8
  refine esR t f g (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp k)) l.le
   (u5n (upw.mp c) j a) ?_
  intro i h
  rw[mul_comm (1048575+e) i]
  exact(ug4 _ _ _).mp d j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h)
 obtain⟨P,R,eq,pd,rc⟩:=p
 refine⟨t.u^1860,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=1860*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
omit [CharP K 2] in
lemma bHj(G:K[X][X][X])(W e:ℕ)
  (m:wdeg 1048575 G<=W+9300*e)(g:totalDegree G<=12149):
  wdeg (1048575+e) G<=W+21449*e:=by
 apply(ug4 _ _ _).mpr
 intro l j a n
 have f:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at f
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero f) _).trans
  (u5n (upw.mp g) l k)
 have w:=(ug4 _ _ _).mp m l j a n
 have b:=Nat.mul_le_mul_right e d
 rw[add_mul] at b
 rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have c:a+j*1048575+l*1048574<=W+9300*e:=w
 clear*-c b
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add c b
 rw[add_assoc W,<-add_mul 9300] at h
 convert h using 1
 ac_rfl
private lemma fnP(F:K[X][X][X])(R:K[X][X])(W H e β:ℕ)
  (v:1048575*19589<=W+1860*H)(q:0< e)
  (p:bo3 F H e β)
  (m:Cap 1048575 (W+1860*H+9300*e) R)
  (t:R.natDegree<=19589)
  (b:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*1860) k),(R.coeff k).coeff
   (index (W+1860*H) H k j)=0)
  (d:Cap (1048575+e) (W+1860*H+21449*e) R)
  (u:a1Y (F.coeff 1) R (1048575+e) (W+1860*H) e (β*1860)):
  Cap 1048575 (W+1860*H) R:=by
 by_contra l
 obtain⟨k,a,c,n,_⟩:=dxA R _ _ _ q l
 have s:=(le_natDegree_of_ne_zero c.nz).trans t
 have g:=m k c.nz
 have f:=d k c.nz
 rw[c.deg] at g f
 have h:=agX _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 b
 have o:=bF7 _ R _ _ _ _ _ _ _ q c p.hn p.hd p.hc u s f
 obtain⟨j,eq⟩:=bGc e (β*1860) (W+1860*H) H k a (by omega) n h g (fun _=>o)
 have r:(R.coeff k).coeff (index (W+1860*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at r
 exact leadingCoeff_ne_zero.mpr c.nz r
lemma bF4(F G:K[X][X][X])(W H e β:ℕ)
  (m:1048575*19589<=W+1860*H)(h:0< e)
  (p:bo3 F H e β)(R:K[X][X])(f:R=F.resultant G 1 1860)
  (l:wdeg 1048575 G<=W+9300*e)(g:totalDegree G<=12149)
  (c:Cap 1048575 (W+1860*H+9300*e) R)
  (n:R.natDegree<=19589)
  (a:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*1860) k),(R.coeff k).coeff
   (index (W+1860*H) H k j)=0):
  Cap 1048575 (W+1860*H) R:=by
 have w:=bHj G W e l g
 have b:Cap (1048575+e) (W+1860*H+21449*e) R:=by
  apply Cap.cQK
  have d:=uu4 F G (1048575+e) _ _ 1 1860 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[f]
  omega
 obtain⟨t⟩:=p.shift
 refine fnP F R W H e β m h p c n a z b ?_
 rw[f]
 exact truncate F G W H e β t p.hc p.hy w g
end
section
def check(E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*1860) top->K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
lemma row_zero(Q:Tri K)(E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (z:K)(k:Fin 19590)(j:Fin (height e (β*1860) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l<=top
  ·exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[a5m,coeff_map,t,map_zero]
end
lemma bG5(F G:ContactPoly (Polynomial K))(W H e β top:ℕ)
  (q:1048575*19589<=W+1860*H)(m:many F H e β top)
  (p:F.natDegree<=1)(h:contactDeriv F=0)
  (j:G.natDegree<=1860)(dg:contactDeriv G=0)
  (n:wdeg 1048575 G<=W+9300*e)(l:totalDegree G<=12149)
  (Q:Tri K)(d:Q=F.resultant G 1 1860)
  (r:Q.natDegree<=19589)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (a:tG Q 1048575<=W+1860*H+9300*e)
  (test:check (W+1860*H) H e β top Q=0):
  tG Q 1048575<=W+1860*H:=by
 by_cases zero:e=0
 ·simpa only[zero,mul_zero,add_zero] using a
 obtain⟨S,sz,g⟩:=m.resolve_left zero
 refine dxD Q S _ _ _ sz zz ?_
 intro z o
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=ccT Q z _ _ a
 have b:(specialize Q z).natDegree<=19589:=natDegree_map_le.trans r
 have f:=cuk F G 1860 p j h dg (by decide) z
 rw[<-d] at f
 exact bF4 (ubu F z) (ubu G z) W H e β q (by omega) (g z o)
  (specialize Q z) (by rw[d,aQ8])
  (urK.uzR _ _ _ n z) (dx1 G z _ l) c b f t
end
end
end
end ProximityPrize.SubmissionBinaryLower.DC.dgI
end
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open dgI
open ulB (al8)
open Polynomial ubi ubw ucq
section
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)}{x:ι↪K}{y:ι->K[X]}{k:ι->ℕ}{U:Finset ι}
 {S:Finset K}{P:K->K[X]}{t:K[X]}{H:ℕ}
open uf8
namespace auN
variable (p:auN F x y k U S P t H)
set_option maxHeartbeats 2000000 in
lemma jWv[Fintype K]{E:Type}(w W WF s q T J d b e β:ℕ)(bonus:K->ℕ)(h:ℕ)
  (R:Finset ι)(z:azj E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w)(O:F.natDegree<=1)(L:contactDeriv F=0)
  (a:wdeg w F<=WF)(v:w-1<=WF)
  (hy:∀i,(y i).natDegree<=q)(M:mixed q F<=H)
  (n:T+s*H+H< Fintype.card K)(tr:t.natDegree< Fintype.card K)
  (o:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(g:s%2=0)
  (ww:w=1048575)(ss:s=1860)(jj:J=12149)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β):
  ∃A:afD K w (W+9300*e) s q T→ₗ[K] (Rows e (β*1860) (T+s*H)⊕E⊕p.aBU s J (T+s*H) d b->K),
   ∀u:afD K w (W+9300*e) s q T,totalDegree (source q T u)<=J ->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<=J+4*s ->
   (∀i∈R,ahY (F.resultant (source q T u) 1 s) (x i) (y i) h) ->
   A u=0->bsf F (source q T u) x y k U S P t s d b/\bBb x S P t bonus F (source q T u) /\
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)):=by
 obtain⟨av,lv⟩:=z
 obtain⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q O L hy M n tr o qh sj g
 let c:Tri K→ₗ[K] (Rows e (β*1860) (T+s*H)->K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine⟨(stack c (stack av at₁)).comp (raw F w (W+9300*e) s q T),?_⟩
 intro u V qn D C f
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain⟨tc,tx⟩:=byT c (stack av at₁) Q f
 obtain⟨tv,tt⟩:=byT av at₁ Q tx
 obtain⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have wt:=DG.uv9 F G q H T s M gz
 have I (i j:ℕ):((Q.coeff i).coeff j).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:tG Q w<=W+s*(WF-(w-1)):=by
  have B:tG Q w<=W+s*(WF-(w-1))+9300*e:=by
   rw[add_right_comm]
   simpa only[one_mul] using uu4 F G w WF (W+9300*e) 1 s a gw (by simpa using v)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact bG5 F G W (WF-(1048575-1)) e β (T+1860*H) lo m O L gs dg gw V Q rfl D I B tc
 refine⟨lt G gs dg V Q rfl qn D I wt tt,lv G gs dg Q rfl D I ?_ C tv,h⟩
 intro j
 by_cases N:Q.coeff j=0
 ·simp[N]
 exact Nat.le_sub_of_add_le ((ukg Q w j N).trans h)
end auN
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end
end UnitClearShape68
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
lemma gzt(f:ℕ->ℕ)(n k r a:ℕ)(e:8*n+k=7425)(bound:∀j∈Finset.range 19590,f j<=3720)
  (b:∀i<12165,f i=0)
  (d:∀i<8*n,f (12165+i)=r*(i/8+1))
  (last:∀i< k,f (12165+(8*n+i))=a):
  (∑i∈Finset.range 19590,(3720-f i))+r*(4*n*(n+1))+k*a=19590*3720:=by
 have g:(∑i∈Finset.range 19590,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 19590=12165+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 12165) (fun i c=>b i (Finset.mem_range.mp c)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-ei8,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i c=>d i (Finset.mem_range.mp c))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i c=>last i (Finset.mem_range.mp c))
   _=_:=by simp
 rw[add_assoc,<-g,<-Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 19590,(3720:ℕ):=Finset.sum_congr rfl (fun j h=>Nat.sub_add_cancel (bound j h))
  _=_:=by simp
lemma gzr(d l:ℕ)(b:l<=d):
  Fintype.card (uru 1860 12149 d l)=56309640*(d-l)+53146584*l:=by
 have c:(∑i∈Finset.range 19590,(3720-lo50 1860 12149 i))=56309640:=by
  have:=gzt (lo50 1860 12149) 743 1481 5 3720 (by decide)
   (by intros;unfold lo50 avl;omega)
   (by intros;unfold lo50 avl;omega) (by intros;unfold lo50 avl;omega)
   (by intros;unfold lo50 avl;omega)
  exact(show ∀u:ℕ,u+5*(4*743*(743+1))+1481*3720=19590*3720->u=56309640 by intro u;omega) _ this
 have a:(∑i∈Finset.range 19590,(3720-av9 1860 12149 i))=53146584:=by
  have:=gzt (av9 1860 12149) 531 3177 7 3720 (by decide)
   (by intros;unfold av9 avl;omega)
   (by intros;unfold av9 avl;omega) (by intros;unfold av9 avl;omega)
   (by intros;unfold av9 avl;omega)
  exact(show ∀u:ℕ,u+7*(4*531*(531+1))+3177*3720=19590*3720->u=53146584 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*1860*d-u6i 1860 12149 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-c,<-a,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i a
 unfold f u6i
 have E:lo50 1860 12149 i<=av9 1860 12149 i/\av9 1860 12149 i<=3720:=by
  unfold lo50 av9 avl;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*1860=3720 by decide]
 zify [b,E.1,E.2,E.1.trans E.2]
 ring
lemma jWu(d:ℕ):Fintype.card (a5W 1860 12149 d)=57490164*d:=by
 unfold a5W
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,<-Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*1860-urf 1860 12149 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (12150+(6324+(3+1113))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 12150,f k)=12150*3720:=by
  calc
   _ = ∑_∈Finset.range 12150,3720:=Finset.sum_congr rfl fun k a=>by
    replace a:=Finset.mem_range.mp a
    unfold f urf uwe;omega
   _=_:=by simp
 have c:(∑k∈Finset.range 3,f (12150+(6324+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f urf uwe;omega
 have last:(∑k∈Finset.range 1113,f (12150+(6324+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k a
  unfold f urf uwe;omega
 have b:(∑k∈Finset.range 6324,(f (12150+k)+(k+1)/2+(k+1-1876)/8))=6324*3720:=by
  calc
   _ = ∑_∈Finset.range 6324,3720:=Finset.sum_congr rfl fun k a=>by
    replace a:=Finset.mem_range.mp a
    unfold f urf uwe;omega
   _=_:=by simp
 have e:(∑k∈Finset.range 6324,(k+1-1876)/8)+3*556=4*556*556:=by
  rw[show 6324=1876+8*556 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 1876)
   (by intro k a;replace a:=Finset.mem_range.mp a;omega),zero_add]
  simp only[show ∀k,1876+k+1-1876=k+1 by intro k;omega]
  exact fxb 556
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at b
 have g:(∑k∈Finset.range 6324,(k+1)/2)=3162*3162:=eDl 3162
 omega
end akH
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitCountShape68
section ProofsExcRows73
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace ecW
section
def height(d k:ℕ):ℕ:=
 if k<608 then
  (24475000000+260114800*d+210000000-1048575*k-2039000*(15776-k))/2+1
 else if k<2768 then
  (24415000000+260114800*d+210000000-1048575*k-2039000*(15776-k))/2+1
 else if k<10776 then
  (24315000000+260114800*d+210000000-1048575*k-2039000*(15776-k))/2+1
 else
  (24310000000+260114800*d+210000000-1048575*k-2094152*(15776-k))/2+1
def charge(d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant(a b c e:ℤ)(k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
lemma delta(a b c e:ℤ)(k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
lemma chunk(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma total(d:ℕ)(l:36<=d):
  ∑ k∈Finset.range 22338,charge d k<=167755737234579688+10677306110625000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24310000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24315000002+260114800*(d:ℤ)+210000000-2039000*15776
 have b:=chunk d 4600 8800 5 (-23000) 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have c:=chunk d 8800 10776 0 21000 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=chunk d 10776 15776 0 21000 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have h:=chunk d 15776 22338 0 21000 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4600<=8800 by decide),z]
 unfold ant at b c h j
 dsimp[e,f,g] at b c h j
 linarith only[b,c,h,j]
end
section
abbrev Rows(q d:ℕ):=rows 2200 1050 22337 q (height d)
lemma MS(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(335511474469159376+21354612221250000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 22338,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji(d k:ℕ):ℤ:=(8880-free 2200 1776 k:ℕ)*(height d k:ℤ)
lemma uoq(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8880-free 2200 1776 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold uji
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma u88(d:ℕ)(n:36<=d):
  ∑ k∈Finset.range 22338,uji d k<=261767340569978260+19736829523224000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 1696,uji d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:8880-free 2200 1776 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=24310000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let b:ℤ:=24415000002+260114800*(d:ℤ)+210000000-2039000*15776
 let g:ℤ:=24315000002+260114800*(d:ℤ)+210000000-2039000*15776
 have c:=uoq d 1696 2768 5 (-8480) 990425 b (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,b];split_ifs<;>omega)
 have h:=uoq d 2768 8800 5 (-8480) 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=uoq d 8800 10776 0 35520 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have m:=uoq d 10776 15776 0 35520 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have l:=uoq d 15776 22338 0 35520 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 1696<=2768 by decide),z]
 unfold ant at c h j l m
 dsimp[e,f,g,b] at c h j l m
 linarith only[c,h,j,l,m]
end
section
abbrev utV(q d:ℕ):=rows 2200 1776 22337 q (height d)
lemma u8F(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(523534681139956520+39473659046448000*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 22338,(8880-free 2200 1776 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
end
section
def uop(d k:ℕ):ℤ:=(10240-free 2200 2048 k:ℕ)*(height d k:ℤ)
lemma uxu(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(10240-free 2200 2048 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uop d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold uop
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma fwA(d:ℕ)(n:36<=d):
  ∑ k∈Finset.range 22338,uop d k<=289377365014559040+23484079748096000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 608,uop d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:10240-free 2200 2048 k=0:=by unfold free;omega
  simp[uop,e]
 let e:ℤ:=24310000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let b:ℤ:=24415000002+260114800*(d:ℤ)+210000000-2039000*15776
 let g:ℤ:=24315000002+260114800*(d:ℤ)+210000000-2039000*15776
 have c:=uxu d 608 2768 5 (-3040) 990425 b (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,b];split_ifs<;>omega)
 have h:=uxu d 2768 8800 5 (-3040) 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=uxu d 8800 10776 0 40960 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have m:=uxu d 10776 15776 0 40960 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have l:=uxu d 15776 22338 0 40960 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uop d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 608<=2768 by decide),z]
 unfold ant at c h j l m
 dsimp[e,f,g,b] at c h j l m
 linarith only[c,h,j,l,m]
end
section
abbrev u6B(q d:ℕ):=rows 2200 2048 22337 q (height d)
lemma fuV(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (u6B q d)<=q*(578754730029118080+46968159496192000*(d:ℤ)):=by
 have E:Fintype.card (u6B q d)=(∑ k∈Finset.range 22338,(10240-free 2200 2048 k)*height d k)*q:=by
  unfold u6B rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (fwA d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uop at h
 linarith only[h]
def ue2(a:Bool)(d:ℕ):ℕ:=
 if d=0 then 0 else if a then (660427630*d+555046127)/555046128 else d
def ufI(a:Bool):ℕ:=if a then 2048 else 1776
end
section
lemma u1q(a:Bool)(q d:ℕ)(b:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI a) 22337 q (height (d+1)))<=
   q*(626239996725310080+39473659046448000*(ue2 a d:ℤ)):=by
 cases a
 ·apply(u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply(fuV q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true,if_neg (show d≠0 by omega)]
  omega
private lemma ups(x a b u m W C:ℕ)(d:a<=x)(e:x<=b)
  (j:a*m+W<=C+a*u)(k:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
 ·have c:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at c
  have f:=Nat.mul_le_mul_right m d
  have g:=Nat.mul_le_mul_right u d
  omega
 ·have c:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at c
  have f:=Nat.mul_le_mul_right m e
  have g:=Nat.mul_le_mul_right u e
  omega
lemma u7L(a:ℕ)(E:a<=2048) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (w W j h:ℕ)(B:K->ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (M:36<=d)(I:d<=11650)(v:A≠0)(D:A.natDegree<=382597)
  (C:100000000000<=g.S.card)(p:1000000000000000<=Fintype.card K)
  (o:W+15130*2097152<=25687000000+15130*U.card)
  (f:W+5000*2097152<=24629000000+5000*U.card)
  (l:1940000<=U.card)(c:U.card<=2097152)(m:W<=24330000000+75000000)
  (J:w=1048575)(L:j=22337)(H:h=15738)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (s:F.natDegree<=1)(r:contactDeriv F=0)
  (z:g.aZz A F x P t a B)
  (top:ℕ)(N:top<=260092400*q):
  azj (rows 2200 a 22337 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.bH2 260114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ v ?_ ?_ (by omega) ?_ F P t s r (by decide) (by omega) z
 ·omega
 ·intro k u
  have G:=Nat.mul_le_mul (show 15738-k<=15776 by omega) c
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d C
  omega
 intro k u
 have b:=Nat.mul_le_mul_left (15776-k) l
 have n:(15776-k)*U.card<=(15738-k)*U.card+38*U.card:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw[Nat.add_mul] at t
  exact t
 unfold height
 split
 ·have e:=ups (15776-k) 5000 15776 U.card 2039000 (W+38*U.card) 24945000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[o,l])
  rw[mul_comm _ 2039000] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 15168 U.card 2039000 (W+38*U.card) 24885000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[o])
  rw[mul_comm _ 2039000] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 13008 U.card 2039000 (W+38*U.card) 24785000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[f,o])
  rw[mul_comm _ 2039000] at e
  omega
 ·have e:=ups (15776-k) 0 5000 U.card 2094152 (W+38*U.card) 24692000000
   (by omega) (by omega) (by linarith only[m,c]) (by linarith only[f,m])
  rw[mul_comm _ 2094152] at e
  omega
end
end ecW
end
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace b9X
section
def height(d k:ℕ):ℕ:=
 (22500000000+260114800*d-1048575*k-1991711*(14432-k))/2+1
def charge(d k:ℕ):ℤ:=(5250-free 1860 1050 k:ℕ)*(height d k:ℤ)
def ant(a b c e:ℤ)(k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
lemma delta(a b c e:ℤ)(k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
lemma chunk(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 1860 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma total(d:ℕ)(h:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=134805588212167250+9729577836825000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 3240,charge d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:5250-free 1860 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=22500000002+260114800*(d:ℤ)
 let f:ℤ:=e-1991711*14432
 have b:=chunk d 3240 7440 5 (-16200) 943136 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,f,e];omega)
 have c:=chunk d 7440 14432 0 21000 943136 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,f,e];omega)
 have g:=chunk d 14432 19590 0 21000 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 14432<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 7440<=14432 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 3240<=7440 by decide),z]
 unfold ant at b c g
 dsimp[e,f] at b c g
 linarith only[b,c,g]
end
section
abbrev Rows(q d:ℕ):=rows 1860 1050 19589 q (height d)
lemma MS(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(269611176424334500+19459155673650000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5250-free 1860 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji(d k:ℕ):ℤ:=(8210-free 1860 1642 k:ℕ)*(height d k:ℤ)
lemma uoq(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8210-free 1860 1642 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold uji
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma u88(d:ℕ)(h:36<=d):
  ∑ k∈Finset.range 19590,uji d k<=198111846601918370+16479447648609000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 872,uji d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:8210-free 1860 1642 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=22500000002+260114800*(d:ℤ)
 let f:ℤ:=e-1991711*14432
 have b:=uoq d 872 7440 5 (-4360) 943136 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,f,e];omega)
 have c:=uoq d 7440 14432 0 32840 943136 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,f,e];omega)
 have g:=uoq d 14432 19590 0 32840 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 14432<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 7440<=14432 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 872<=7440 by decide),z]
 unfold ant at b c g
 dsimp[e,f] at b c g
 linarith only[b,c,g]
end
section
abbrev utV(q d:ℕ):=rows 1860 1642 19589 q (height d)
lemma u8F(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(396223693203836740+32958895297218000*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 19590,(8210-free 1860 1642 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
def ue2(a:Bool)(d:ℕ):ℕ:=
 if a then d else if d=0 then 0 else d
def ufI(a:Bool):ℕ:=if a then 1050 else 1642
end
section
lemma u1q(a:Bool)(q d:ℕ)(b:36<=d):
  (2:ℤ)*Fintype.card (rows 1860 (ufI a) 19589 q (height (d+1)))<=
   q*(429182588501054740+32958895297218000*(ue2 a d:ℤ)):=by
 cases a
 ·apply(u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply(MS q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true]
  omega
lemma u7L(a:ℕ)(u:a<=1642) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (w W j h:ℕ)(B:K->ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (H:36<=d)(D:d<=11650)(o:A≠0)(s:A.natDegree<=382597)
  (r:100000000000<=g.S.card)(e:1000000000000000<=Fintype.card K)
  (c:1975069<=U.card)(b:U.card<=2097152)(J:W<=22450000000)
  (E:w=1048575)(G:j=19589)(C:h=14432)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (l:F.natDegree<=1)(f:contactDeriv F=0)
  (p:g.aZz A F x P t a B)
  (top:ℕ)(I:top<=260092400*q):
  azj (rows 1860 a 19589 q (height (d+1))) F x y U g.S P t 1860 j w W top h B:=by
 subst j w h
 refine g.bH2 260114800 1860 a 19589 1048575 W top 14432 B A (height (d+1)) x y U yd
  ?_ o ?_ ?_ (by omega) ?_ F P t l f (by decide) (by omega) p
 ·omega
 ·intro k m
  have v:=Nat.mul_le_mul (show 14432-k<=14432 by omega) b
  unfold height
  omega
 ·have:=Nat.mul_le_mul_right d r
  omega
 intro k m
 have n:=Nat.mul_le_mul_left (14432-k) c
 have z:1048575*k<=22500000000:=by omega
 rw[mul_comm _ 1975069] at n
 unfold height
 omega
end
end b9X
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end ProofsExcRows73
section ProofsExcCapture73
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial LA Sc ubw
variable {K:Type} [Field K] [CharP K 2]
private lemma fzP(n:ℕ)(h:n<=5):
  Pl ((Polynomial.X:Nu K)^n) 0 5 0:=by
 have o:ukd.auG (aee:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.aOD
 have b:=(o.pow n) 0
 change Pl (((Polynomial.C (Polynomial.X:Nu K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW MX
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma hyH{A:Type*} [Fintype A]{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wp:W/(w-1)<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (k c:I->ℕ)(n:R->I)(G:B->I)(f:R->ℕ)(d:B->ℕ)
  (Q:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wl:F=∑ e,cC (Q e)*ucS e.1)(height:mixed q F<=H)
  (wn:Irreducible F)(N:F.natDegree=1)(wq:contactDeriv F=0)
  (wf:Irreducible (adY F))
  (wg:totalDegree F=5)
  (wj:∀ j,(F.coeff j).natDegree<=5)
  (wr:∀ i,twOrdGE (localized (x i) (y i) Q) (k i))
  (P:∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) Q) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (hd:∀ i,db i<=JB)(wk:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(hL:∀ i,Pl (L i) 0 (db i) H)
  (wi:∀ i,GU (F.coeff 1) (x (G i))=0)
  (extra:afD K w W s q T→ₗ[K] (A->K))
  (wb:(∑ i,Fintype.card (FC (c i) s q T))+
    (∑ r,Fintype.card (DG.acV (c (n r)) s (f r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H d)+Fintype.card A+
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J)+
    (∑ i,Fintype.card (FC (c i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H d db)):
  ∃ (u:afD K w W s q T)(v:Aux K c k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) Q*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< f r,∀ j,2*c (n r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (G r)) (y (G r)) Q) (a r) (L r) (d r)
    (alc (x (G r)) (y (G r)) u))/\extra u=0:=by
 classical
 let U:=Tg w W s q T J->K
 let V:=Aux K c k s 1 q T H
 let C:=ud7 B s JB T H d db->K
 let bx:=x∘G
 let S:=y∘G
 let bf (r:B):=localized (bx r) (S r) Q
 let wh:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((KW.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let m:=(KW.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let M:=(primary c k x y Q).comp
  (wh.comp (LinearMap.fst K (U×V) C))
 let o:((U×V)×C)→ₗ[K]((r:R)->DG.acV (c (n r)) s (f r) J (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (DG.equations F (x (n i)) (y (n i)) (c (n i)) (f i) J (T+s*H)).comp m)
 let D (i:B):C→ₗ[K] ut0 K s JB T H (db i) (d i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let O (i:B):((U×V)×C)→ₗ[K] bWL K s JB T H (d i):=
  (ug8.urh (bf i) (a i) (L i) (alc (bx i) (S i))).comp
   (m.prod ((D i).comp (LinearMap.snd K (U×V) C)))
 let E:((U×V)×C)→ₗ[K](ud2 B s JB T H d->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (O r.1))
 let we:=M.prod (o.prod (E.prod (extra.comp m)))
 have bz (uvz:(U×V)×C)(h:E uvz=0)(i:B):O i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wo:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wa:0< w:=by omega
 have wm:=wl ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.bWM.caG (by omega) _ _ (hy (G r)) Q F wl height wj N (wi r) j
 have wd:∀ u,we u=0->wo u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary c k x y Q (KW.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:KW.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp c k x y Q wa hs hH hy wm wr P
   (KW.extend w W s q T J u,v) p uu
  have ez:E ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
   have e:m ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (m ((u,v),z),D i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.caH (bf i) (a i) (L i) g (0,D i z)
    hH (hd i) (wk i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K c s q T ×
    (((r:R)->DG.acV (c (n r)) s (f r) J (T+s*H)->K)×((ud2 B s JB T H d->K)×(A->K))))+
    Module.finrank K (Tg w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wb
 have ws:Module.finrank K (Rows K c s q T ×
    (((r:R)->DG.acV (c (n r)) s (f r) J (T+s*H)->K)×((ud2 B s JB T H d->K)×(A->K))))+
    Module.finrank K (Tg w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)->K)<Module.finrank K ((U×V)×C):=by
  rw[N,wg]
  exact sz
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=co5 we wo
  (cOX F w W s q T J) wd ws
 let U':=KW.extend w W s q T J u
 have hp:primary c k x y Q (U',v)=0:=congrArg Prod.fst zero
 have wc:=ehp F w W s q T J wa wn (by omega) wq wf u notBad
 refine⟨U',v,N ▸ wc,u5o wa u,?_,?_,?_,?_⟩
 ·exact uyy c k x y Q wa hs hH hy wm (U',v) hp
 ·have er:o ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.equations F (x (n i)) (y (n i)) (c (n i)) (f i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.dti F (x (n i)) (y (n i)) (c (n i)) (f i) J H wa
   (hy (n i)) height U' eo l j hl lo hi
 ·have eb:E ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
  change ug8.urh (bf i) (a i) (L i) g (U',D i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+2*j) JB T:=
   (cqM hw (bx i) (S i) (hy (G i)) U' j).mono le_rfl wp le_rfl
  exact ug8.cqL (bf i) (a i) (L i) g (U',D i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 ·exact congrArg (fun p=>p.2.2.2) zero
end ProximityPrize.SubmissionBinaryLower.udj
namespace ProximityPrize.SubmissionBinaryLower.DC
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open MX Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
lemma k4e{w W WF s q T H J d d1 e β:ℕ}{bonus:K->ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(f:R->I)
  (c:Finset I)(g:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)
  (wp: ∀ i∈c,∃ r,f r=i/\br r=g)
  (ex:E->I)
  (wn: ∀ i,b i≠0 ->
   (∃ r:R,f r=i/\br r=b i)\/(∃ j:E,ex j=i/\g=b i))
  (wu:∀j:E,k (ex j)=2)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wf:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wD:Irreducible F)(o:F.natDegree=1)(ws:contactDeriv F=0)
  (_fweight:wdeg w F<=WF)(_hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (wz: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wg: ∀ r,k (f r)=2)
  (wi: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w (W+11000*e) s q T)(v:Aux K m k s 1 q T H)
  (M:resultant F (source q T u) 1 s≠0)
  (wa:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (N: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (D: ∀ r,∀ l< br r,∀ j,2*m (f r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (wk:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Nu K)^3*L j)
  (we:∀j:E,ato (localized (x (ex j)) (y (ex j)) fc)
    ((X:Nu K)^3) (L j) g (alc (x (ex j)) (y (ex j)) u))
  (U:Finset I)(S:Finset K)(A:K->K[X])(t:K[X])
  (p:auN F x y k U S A t H)
  (ww:w=1048575)(ss:s=2200)(r:al8 F S (WF-(w-1)) e β)
  (wE:(∀i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) ->
    bsf F (source q T u) x y k U S A t s d d1/\bBb x S A t bonus F (source q T u) /\
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*g*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.alk F (x i) (y i) 1≠0)->OZ (k i) (m i) s d d1 (i∈U)<=
    Da Q' (x i) (y i)+(if i∈c then 2*g else 0)) /\
   ∀ z∉afx,z∈S -> ∀ (B:Finset I),(A z).natDegree<=w->evalContact (ubu F z) (A z)=0 ->
    (∀ i,i∈B↔(A z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0->i∈B->(uht.alk F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈B then 2*al6 (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q' z (A z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wr:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wr u
 have wt:F.coeff 1≠0:=by rw[<-o,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wD.ne_zero
 have wh (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[wf]
  have p:=u2Y wr hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (wf ▸ wt) (wz i) (N i)
  simpa only[G,source,UL] using p
 obtain⟨fp,mv,wc⟩:=wE wh
 have wb (r:R):ahY Q (x (f r)) (y (f r)) (2*m (f r)+3*s):=by
  simpa only[UL,wg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using wh (f r)
 have wF (i:I)(hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*g)∣Q:=by
  obtain⟨r,hr,hb⟩:=wp i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs ws Gi _ wa (wb r) (D r)
  rintro⟨a,h⟩
  exact wi r (by simp[GU,h])
 have wl (r:R):C ((X:(Polynomial K)[X])-C (C (x (f r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs ws Gi _ wa (wb r) (D r)
  rintro⟨a,h⟩
  exact wi r (by simp[GU,h])
 have O (r:R):al1 (x (f r)) (y (f r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (f r))):=by
  have h:=wz (f r)
  rw[wg r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form wr (x (f r)) (y (f r)) fc F wf h o ws quartic.le
 obtain⟨afx,count,safe⟩:=u1O.afx F q H height
  (fun r:R=>x (f r)) Finset.univ
  (fun r _=>u1O.cpE F _ _ (wi r) (O r))
 have wA (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have wx:afx.card<=Fintype.card R*H:=by simpa only[Finset.card_univ] using count
 obtain⟨Q',qn,eq⟩:=a2h x c g Q M wF
 have ln:=bnv x c g
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at wa
  rw[eq,natDegree_mul ln qn] at wa
  omega
 have wm:tG Q' w+2*g*c.card<=W+s*(WF-(w-1)):=by
  have h:tG Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,b9V,add_comm] at h
  exact h
 refine⟨Q',afx,qn,qp,wx,u8K Q _ Q' M eq _ wA,wm,?_,?_⟩
 ·intro i wC
  have hr:=cpG x c g i (y i) Q Q' qn eq
  have ho:OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i):=by
   apply(aOZ M _ _ _).mp
   exact p.line s d d1 G fp i (m i) wC (wh i)
  omega
 ·intro z hz zS B pd wd V wj wv
  let P:=A z
  let n (i:I):=if i∈B then 2*m i else 2*b i
  have wB (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈B
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.al6 (x i) (y i) z P fc (decode (width q T) u)
     (akf (decode (alw q (T-H)) (v i))) (m i) (N i) (wf ▸ wd) ((V i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((V i).mpr eq)
   rcases wn i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have wq:g=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-wq]
    exact u9N.cpB (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 g (L j) (wk j) (we j) (wf ▸ wd) (he.symm ▸ hh)
   have wq:br r=b (f r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-wq]
   exact und.cpF F G (x (f r)) (y (f r)) z P s (br r)
    o.le Gs wd (O r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (wl r)
  have dG:(evalContact (ubu G z) P).natDegree<=W:=by
   subst w s
   exact fSR F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd wd
  have wy (i:I)(hk:k i=0):b i=0:=by
   by_contra hb
   rcases wn i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=wu r;rw[hr,hk] at this;contradiction
   have h:=wg r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS wd B m b V wj wy wB dG wv
  have wo:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s o.le Gs (by omega) z P wd vanish
  rw[eq,uiw.u89] at wo
  exact(mul_eq_zero.mp wo).resolve_left (b0l x c g z P)
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.DC
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4650
local notation (priority:=high) "X" => Polynomial.X
open MX Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
lemma jds{w W WF s q T H J d d1 e β:ℕ}{bonus:K->ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(f:R->I)
  (c:Finset I)(g:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)
  (wp: ∀ i∈c,∃ r,f r=i/\br r=g)
  (ex:E->I)
  (wn: ∀ i,b i≠0 ->
   (∃ r:R,f r=i/\br r=b i)\/(∃ j:E,ex j=i/\g=b i))
  (wu:∀j:E,k (ex j)=2)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wf:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wD:Irreducible F)(o:F.natDegree=1)(ws:contactDeriv F=0)
  (_fweight:wdeg w F<=WF)(_hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (wz: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wg: ∀ r,k (f r)=2)
  (wi: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w (W+9300*e) s q T)(v:Aux K m k s 1 q T H)
  (M:resultant F (source q T u) 1 s≠0)
  (wa:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (N: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (D: ∀ r,∀ l< br r,∀ j,2*m (f r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (wk:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Nu K)^3*L j)
  (we:∀j:E,ato (localized (x (ex j)) (y (ex j)) fc)
    ((X:Nu K)^3) (L j) g (alc (x (ex j)) (y (ex j)) u))
  (U:Finset I)(S:Finset K)(A:K->K[X])(t:K[X])
  (p:auN F x y k U S A t H)
  (ww:w=1048575)(ss:s=1860)(r:al8 F S (WF-(w-1)) e β)
  (wE:(∀i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) ->
    bsf F (source q T u) x y k U S A t s d d1/\bBb x S A t bonus F (source q T u) /\
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*g*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.alk F (x i) (y i) 1≠0)->OZ (k i) (m i) s d d1 (i∈U)<=
    Da Q' (x i) (y i)+(if i∈c then 2*g else 0)) /\
   ∀ z∉afx,z∈S -> ∀ (B:Finset I),(A z).natDegree<=w->evalContact (ubu F z) (A z)=0 ->
    (∀ i,i∈B↔(A z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0->i∈B->(uht.alk F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈B then 2*al6 (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q' z (A z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wr:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wr u
 have wt:F.coeff 1≠0:=by rw[<-o,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wD.ne_zero
 have wh (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[wf]
  have p:=u2Y wr hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (wf ▸ wt) (wz i) (N i)
  simpa only[G,source,UL] using p
 obtain⟨fp,mv,wc⟩:=wE wh
 have wb (r:R):ahY Q (x (f r)) (y (f r)) (2*m (f r)+3*s):=by
  simpa only[UL,wg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using wh (f r)
 have wF (i:I)(hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*g)∣Q:=by
  obtain⟨r,hr,hb⟩:=wp i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs ws Gi _ wa (wb r) (D r)
  rintro⟨a,h⟩
  exact wi r (by simp[GU,h])
 have wl (r:R):C ((X:(Polynomial K)[X])-C (C (x (f r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs ws Gi _ wa (wb r) (D r)
  rintro⟨a,h⟩
  exact wi r (by simp[GU,h])
 have O (r:R):al1 (x (f r)) (y (f r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (f r))):=by
  have h:=wz (f r)
  rw[wg r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form wr (x (f r)) (y (f r)) fc F wf h o ws quartic.le
 obtain⟨afx,count,safe⟩:=u1O.afx F q H height
  (fun r:R=>x (f r)) Finset.univ
  (fun r _=>u1O.cpE F _ _ (wi r) (O r))
 have wA (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have wx:afx.card<=Fintype.card R*H:=by simpa only[Finset.card_univ] using count
 obtain⟨Q',qn,eq⟩:=a2h x c g Q M wF
 have ln:=bnv x c g
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at wa
  rw[eq,natDegree_mul ln qn] at wa
  omega
 have wm:tG Q' w+2*g*c.card<=W+s*(WF-(w-1)):=by
  have h:tG Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,b9V,add_comm] at h
  exact h
 refine⟨Q',afx,qn,qp,wx,u8K Q _ Q' M eq _ wA,wm,?_,?_⟩
 ·intro i wC
  have hr:=cpG x c g i (y i) Q Q' qn eq
  have ho:OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i):=by
   apply(aOZ M _ _ _).mp
   exact p.line s d d1 G fp i (m i) wC (wh i)
  omega
 ·intro z hz zS B pd wd V wj wv
  let P:=A z
  let n (i:I):=if i∈B then 2*m i else 2*b i
  have wB (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈B
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.al6 (x i) (y i) z P fc (decode (width q T) u)
     (akf (decode (alw q (T-H)) (v i))) (m i) (N i) (wf ▸ wd) ((V i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((V i).mpr eq)
   rcases wn i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have wq:g=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-wq]
    exact u9N.cpB (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 g (L j) (wk j) (we j) (wf ▸ wd) (he.symm ▸ hh)
   have wq:br r=b (f r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-wq]
   exact und.cpF F G (x (f r)) (y (f r)) z P s (br r)
    o.le Gs wd (O r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (wl r)
  have dG:(evalContact (ubu G z) P).natDegree<=W:=by
   subst w s
   exact iyx F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd wd
  have wy (i:I)(hk:k i=0):b i=0:=by
   by_contra hb
   rcases wn i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=wu r;rw[hr,hk] at this;contradiction
   have h:=wg r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS wd B m b V wj wy wB dG wv
  have wo:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s o.le Gs (by omega) z P wd vanish
  rw[eq,uiw.u89] at wo
  exact(mul_eq_zero.mp wo).resolve_left (b0l x c g z P)
end
end ProximityPrize.SubmissionBinaryLower.DC
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open ulB ukL Sc
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
lemma lkn
  {f:Type} [Field f] [CharP f 2] [Fintype f]
  {D R' I:Type} [Fintype I] [Fintype D] [DecidableEq D] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ}{bonus:f->ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:D ↪ f)(y:D->f[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:D->ℕ)(o:R'->D)(br:R'→ℕ)
  (R₀:Finset D)(extra:ℕ)
  (P: ∀ i∈R₀,∃ r,o r=i/\br r=extra)
  (V:I->D)(wk:∀j:I,k (V j)=2)
  (marks: ∀ i,b i≠0->(∃ r,o r=i/\br r=b i)\/(∃ j,V j=i/\extra=b i))
  (fc:KerDIdx w WF 1->f[X])(F:ContactPoly (Polynomial f))
  (wh:F = ∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (O:Irreducible F)(B:F.natDegree=1)(wb:contactDeriv F=0)
  (g:wdeg w F<=WF)(wj:w-1<=WF)
  (wa:Irreducible (adY F))(wc:totalDegree F=5)
  (l:(F.coeff 1).natDegree=4)(N: ∀ j,(F.coeff j).natDegree<=5)
  (M: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (C: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (wl: ∀ r,k (o r)=2)(wm: ∀ r,GU (F.coeff 1) (x (o r))≠0)
  (L:I->Nu f)
  (K:∀j:I,(localized (x (V j)) (y (V j)) fc).coeff 0=(X:Nu f)^3*L j)
  (wg:∀j:I,L j≠0)(hL:∀j:I,Sc.Pl (L j) 0 2 H)
  (wd:∀j:I,GU (F.coeff 1) (x (V j))=0)
  (cap:(W+11000*e)/(w-1)<=JB)(bj:2<=JB)
  (U:Finset D)(S:Finset f)(c:f->f[X])(t:f[X])
  (p:auN F x y k U S c t H)
  (wn:T+s*H+H< Fintype.card f)(tr:t.natDegree< Fintype.card f)
  (wo:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(wf:s%2=0)
  {A:Type} [Fintype A](R:Finset D)(wi:∀i∈R,h<=UL (m i) (k i) s)
  (wp:azj A F x y R S c t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575)(ss:s=2200)(jj:J=13537)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β)
  (G:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (o r)) s (br r) J (T+s*H))) +
    Fintype.card (ud2 I s JB T H (fun _=>extra)) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 I s JB T H (fun _=>extra) (fun _=>2))):
  ∃ (Q:BiPoly (Polynomial f))(E:Finset f),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.alk F (x i) (y i) 1≠0)->OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,z∈S -> ∀ (Az:Finset D),(c z).natDegree<=w->evalContact (ubu F z) (c z)=0 ->
    (∀ i,i∈Az↔(c z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0->i∈Az->(uht.alk F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*al6 (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q z (c z)=0:=by
 obtain⟨e,law⟩:=p.hTs w W WF s q T J d d1 e β bonus h R wp hw B.le wb g wj hy height
  wn tr wo qh sj wf ww ss jj lo r
 obtain⟨u,v,n,td,pr,re,er,ez⟩:=udj.hyH hw hs hH cap x y hy k m o
  V br (fun _=>extra) fc F wh height O B wb wa wc N M C
  (fun _=>(X:Nu f)^3) L (fun _=>2) (fun _=>bj) wg
  (fun _=>fzP 3 (by decide)) hL wd e G
 have we:=udj.uq4 F (source q T u) s J (N 0) l.le td
 refine k4e (W:=W) hw hs x y o R₀ extra k m b br P V marks wk
  fc F wh height O B wb g wj l M wl wm
  u v n we pr re L K er U S c t p ww ss r ?_
 intro M
 exact law u td n we (fun i hi a b hh=>M i a b (hh.trans_le (wi i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.DC
end
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open dgI
open ulB (al8)
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
lemma lkp
  {f:Type} [Field f] [CharP f 2] [Fintype f]
  {D R' I:Type} [Fintype I] [Fintype D] [DecidableEq D] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ}{bonus:f->ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:D ↪ f)(y:D->f[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:D->ℕ)(o:R'->D)(br:R'→ℕ)
  (R₀:Finset D)(extra:ℕ)
  (P: ∀ i∈R₀,∃ r,o r=i/\br r=extra)
  (V:I->D)(wk:∀j:I,k (V j)=2)
  (marks: ∀ i,b i≠0->(∃ r,o r=i/\br r=b i)\/(∃ j,V j=i/\extra=b i))
  (fc:KerDIdx w WF 1->f[X])(F:ContactPoly (Polynomial f))
  (wh:F = ∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (O:Irreducible F)(B:F.natDegree=1)(wb:contactDeriv F=0)
  (g:wdeg w F<=WF)(wj:w-1<=WF)
  (wa:Irreducible (adY F))(wc:totalDegree F=5)
  (l:(F.coeff 1).natDegree=4)(N: ∀ j,(F.coeff j).natDegree<=5)
  (M: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (C: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (wl: ∀ r,k (o r)=2)(wm: ∀ r,GU (F.coeff 1) (x (o r))≠0)
  (L:I->Nu f)
  (K:∀j:I,(localized (x (V j)) (y (V j)) fc).coeff 0=(X:Nu f)^3*L j)
  (wg:∀j:I,L j≠0)(hL:∀j:I,Sc.Pl (L j) 0 2 H)
  (wd:∀j:I,GU (F.coeff 1) (x (V j))=0)
  (cap:(W+9300*e)/(w-1)<=JB)(bj:2<=JB)
  (U:Finset D)(S:Finset f)(c:f->f[X])(t:f[X])
  (p:auN F x y k U S c t H)
  (wn:T+s*H+H< Fintype.card f)(tr:t.natDegree< Fintype.card f)
  (wo:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(wf:s%2=0)
  {A:Type} [Fintype A](R:Finset D)(wi:∀i∈R,h<=UL (m i) (k i) s)
  (wp:azj A F x y R S c t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575)(ss:s=1860)(jj:J=12149)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β)
  (G:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (o r)) s (br r) J (T+s*H))) +
    Fintype.card (ud2 I s JB T H (fun _=>extra)) +
    Fintype.card (Rows e (β*1860) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+9300*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+9300*e) s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 I s JB T H (fun _=>extra) (fun _=>2))):
  ∃ (Q:BiPoly (Polynomial f))(E:Finset f),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.alk F (x i) (y i) 1≠0)->OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,z∈S -> ∀ (Az:Finset D),(c z).natDegree<=w->evalContact (ubu F z) (c z)=0 ->
    (∀ i,i∈Az↔(c z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0->i∈Az->(uht.alk F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*al6 (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q z (c z)=0:=by
 obtain⟨e,law⟩:=p.jWv w W WF s q T J d d1 e β bonus h R wp hw B.le wb g wj hy height
  wn tr wo qh sj wf ww ss jj lo r
 obtain⟨u,v,n,td,pr,re,er,ez⟩:=udj.hyH hw hs hH cap x y hy k m o
  V br (fun _=>extra) fc F wh height O B wb wa wc N M C
  (fun _=>(X:Nu f)^3) L (fun _=>2) (fun _=>bj) wg
  (fun _=>fzP 3 (by decide)) hL wd e G
 have we:=udj.uq4 F (source q T u) s J (N 0) l.le td
 refine jds (W:=W) hw hs x y o R₀ extra k m b br P V marks wk
  fc F wh height O B wb g wj l M wl wm
  u v n we pr re L K er U S c t p ww ss r ?_
 intro M
 exact law u td n we (fun i hi a b hh=>M i a b (hh.trans_le (wi i hi))) ez
