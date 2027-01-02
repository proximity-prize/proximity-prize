import ProximityPrize.SubmissionBinaryLower.BlockInfClear51
import ProximityPrize.SubmissionBinaryLower.TariffJet80
set_option Elab.async false
set_option linter.all false
section UnitClearShape68
section
namespace ProximityPrize.SubmissionBinaryLower.DC.dyi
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
 if k<=10870 then 6750*e else ((108350+extra-5*k)*e+4)/8
def index(E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows(e extra top:ℕ):=(Σk:Fin 21671,Fin (height e extra k))×Fin (top+1)
private def ant(e extra k:ℤ):=(2*(108354+extra)-5*(k-1))*k*e
lemma bF3(e extra:ℕ):
  2*(∑k∈Finset.range 21671,height e extra k)<=(219662550+2700*extra)*e:=by
 have p: ∑k∈Finset.range 10871,height e extra k=10871*(6750*e):=by
  calc
   _= ∑ _k∈Finset.range 10871,6750*e:=by
     refine Finset.sum_congr rfl fun k b=>?_
     rw[Finset.mem_range] at b
     simp[height,show k<=10870 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 10871 21671,(height e extra k:ℤ)) <=
   ant e extra (21671:ℕ)-ant e extra (10871:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>ant e extra k) (show 10871<=21671 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k b=>?_
  rw[Finset.mem_Ico] at b
  have d:8*(height e extra k)<=(108350+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases c:e=0
   ·simp[c]
   omega
  have a:5*k<=108350+extra:=by omega
  zify [a] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 10871<=21671 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
lemma byJ(e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((219662550+2700*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (bF3 e extra)
lemma bGc(e extra E H k a:ℕ)
  (d:1048575*k<=E)
  (f:E< a+1048575*k)
  (c:(a+H*k)%2=0)
  (cap:a+1048575*k<=E+13500*e)
  (b:10870< k->4*(a+1048575*k)<=4*E+(108350+extra-5*k)*e):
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
 ∀ L:ℕ,L<2700 -> ∃(u:K[X])(P R:K[X][X])(B:ℕ),u≠0 /\
  C u*Q=h^(2700-L)*P+R/\P.natDegree<=10870+extra+4*L /\
  Cap D B R/\B+(L+1)*e<=u.natDegree+E+24370*e
lemma bF7(h Q:K[X][X])(w e H E k a extra:ℕ)
  (g:0< e)(c:cd1 Q w (w+e) k a)
  (p:h.coeff 0≠0)(o:(h.coeff 0).natDegree=H)(n:Cap (w+e) H h)
  (v:a1Y h Q (w+e) E e extra)
  (q:k<=21670)(cap:a+(w+e)*k<=E+24370*e):
  4*(a+w*k)<=4*E+(108350+extra-5*k)*e:=by
 let σ:=E+24370*e-(a+(w+e)*k)
 have j:k*e<=21670*e:=Nat.mul_le_mul_right _ q
 have A:σ+(a+w*k)+k*e=E+24370*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have t:k*e<=(10870+extra)*e+4*σ:=by
  by_cases m:2700*e<=σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have s:L<2700:=(Nat.div_lt_iff_lt_mul g).mpr (by omega)
  have y:L*e<=σ:=Nat.div_mul_le_self _ _
  have x:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self _)
  obtain⟨u,P,R,B,un,ea,pc,rc,rb⟩:=v L s
  have l:(h^(2700-L)).coeff 0=(h.coeff 0)^(2700-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have f:(h^(2700-L)).coeff 0≠0:=by
   rw[l]
   exact pow_ne_zero _ p
  have d:((h^(2700-L)).coeff 0).natDegree=(2700-L)*H:=by
   rw[l,natDegree_pow,o]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have r:=eje _ _ Q _ u _ _ _ B _ _ c f d (n.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (r.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 108350,add_mul 10870] at *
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
  (d:wdeg (1048575+e) G<=W+24370*e)
  (c:totalDegree G<=10870):
  a1Y (F.coeff 1) (F.resultant G 1 2700) (1048575+e) (W+2700*H) e (β*2700):=by
 intro L l
 let B:=W+24370*e+2700*H+2700*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 2700 10870 B β L
   (C (t.u^2700)*(F.resultant G 1 2700)):=by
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
 refine⟨t.u^2700,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=2700*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
omit [CharP K 2] in
lemma bHj(G:K[X][X][X])(W e:ℕ)
  (m:wdeg 1048575 G<=W+13500*e)(g:totalDegree G<=10870):
  wdeg (1048575+e) G<=W+24370*e:=by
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
 have c:a+j*1048575+l*1048574<=W+13500*e:=w
 clear*-c b
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add c b
 rw[add_assoc W,<-add_mul 13500] at h
 convert h using 1
 ac_rfl
private lemma fnP(F:K[X][X][X])(R:K[X][X])(W H e β:ℕ)
  (v:1048575*21670<=W+2700*H)(q:0< e)
  (p:bo3 F H e β)
  (m:Cap 1048575 (W+2700*H+13500*e) R)
  (t:R.natDegree<=21670)
  (b:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 21671,∀j:Fin (height e (β*2700) k),(R.coeff k).coeff
   (index (W+2700*H) H k j)=0)
  (d:Cap (1048575+e) (W+2700*H+24370*e) R)
  (u:a1Y (F.coeff 1) R (1048575+e) (W+2700*H) e (β*2700)):
  Cap 1048575 (W+2700*H) R:=by
 by_contra l
 obtain⟨k,a,c,n,_⟩:=dxA R _ _ _ q l
 have s:=(le_natDegree_of_ne_zero c.nz).trans t
 have g:=m k c.nz
 have f:=d k c.nz
 rw[c.deg] at g f
 have h:=agX _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 b
 have o:=bF7 _ R _ _ _ _ _ _ _ q c p.hn p.hd p.hc u s f
 obtain⟨j,eq⟩:=bGc e (β*2700) (W+2700*H) H k a (by omega) n h g (fun _=>o)
 have r:(R.coeff k).coeff (index (W+2700*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at r
 exact leadingCoeff_ne_zero.mpr c.nz r
lemma bF4(F G:K[X][X][X])(W H e β:ℕ)
  (m:1048575*21670<=W+2700*H)(h:0< e)
  (p:bo3 F H e β)(R:K[X][X])(f:R=F.resultant G 1 2700)
  (l:wdeg 1048575 G<=W+13500*e)(g:totalDegree G<=10870)
  (c:Cap 1048575 (W+2700*H+13500*e) R)
  (n:R.natDegree<=21670)
  (a:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 21671,∀j:Fin (height e (β*2700) k),(R.coeff k).coeff
   (index (W+2700*H) H k j)=0):
  Cap 1048575 (W+2700*H) R:=by
 have w:=bHj G W e l g
 have b:Cap (1048575+e) (W+2700*H+24370*e) R:=by
  apply Cap.cQK
  have d:=uu4 F G (1048575+e) _ _ 1 2700 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[f]
  omega
 obtain⟨t⟩:=p.shift
 refine fnP F R W H e β m h p c n a z b ?_
 rw[f]
 exact truncate F G W H e β t p.hc p.hy w g
end
section
def check(E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*2700) top->K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
lemma row_zero(Q:Tri K)(E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (z:K)(k:Fin 21671)(j:Fin (height e (β*2700) k)):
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
  (q:1048575*21670<=W+2700*H)(m:many F H e β top)
  (p:F.natDegree<=1)(h:contactDeriv F=0)
  (j:G.natDegree<=2700)(dg:contactDeriv G=0)
  (n:wdeg 1048575 G<=W+13500*e)(l:totalDegree G<=10870)
  (Q:Tri K)(d:Q=F.resultant G 1 2700)
  (r:Q.natDegree<=21670)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (a:tG Q 1048575<=W+2700*H+13500*e)
  (test:check (W+2700*H) H e β top Q=0):
  tG Q 1048575<=W+2700*H:=by
 by_cases zero:e=0
 ·simpa only[zero,mul_zero,add_zero] using a
 obtain⟨S,sz,g⟩:=m.resolve_left zero
 refine dxD Q S _ _ _ sz zz ?_
 intro z o
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=ccT Q z _ _ a
 have b:(specialize Q z).natDegree<=21670:=natDegree_map_le.trans r
 have f:=cuk F G 2700 p j h dg (by decide) z
 rw[<-d] at f
 exact bF4 (ubu F z) (ubu G z) W H e β q (by omega) (g z o)
  (specialize Q z) (by rw[d,aQ8])
  (urK.uzR _ _ _ n z) (dx1 G z _ l) c b f t
end
end
end
end ProximityPrize.SubmissionBinaryLower.DC.dyi
end
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open dyi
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
lemma jdA[Fintype K]{E:Type}(w W WF s q T J d b e β:ℕ)(bonus:K->ℕ)(h:ℕ)
  (R:Finset ι)(z:azj E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w)(O:F.natDegree<=1)(L:contactDeriv F=0)
  (a:wdeg w F<=WF)(v:w-1<=WF)
  (hy:∀i,(y i).natDegree<=q)(M:mixed q F<=H)
  (n:T+s*H+H< Fintype.card K)(tr:t.natDegree< Fintype.card K)
  (o:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(g:s%2=0)
  (ww:w=1048575)(ss:s=2700)(jj:J=10870)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β):
  ∃A:afD K w (W+13500*e) s q T→ₗ[K] (Rows e (β*2700) (T+s*H)⊕E⊕p.aBU s J (T+s*H) d b->K),
   ∀u:afD K w (W+13500*e) s q T,totalDegree (source q T u)<=J ->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<=J+4*s ->
   (∀i∈R,ahY (F.resultant (source q T u) 1 s) (x i) (y i) h) ->
   A u=0->bsf F (source q T u) x y k U S P t s d b/\bBb x S P t bonus F (source q T u) /\
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)):=by
 obtain⟨av,lv⟩:=z
 obtain⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q O L hy M n tr o qh sj g
 let c:Tri K→ₗ[K] (Rows e (β*2700) (T+s*H)->K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine⟨(stack c (stack av at₁)).comp (raw F w (W+13500*e) s q T),?_⟩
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
  have B:tG Q w<=W+s*(WF-(w-1))+13500*e:=by
   rw[add_right_comm]
   simpa only[one_mul] using uu4 F G w WF (W+13500*e) 1 s a gw (by simpa using v)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact bG5 F G W (WF-(1048575-1)) e β (T+2700*H) lo m O L gs dg gw V Q rfl D I B tc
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
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open ulB
open Polynomial ubi ubw ucq
section
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6750
local notation (priority:=high) "X" => Polynomial.X
open MX Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
lemma iyy(F G:ContactPoly (Polynomial K))(S:Finset K)(W H e β:ℕ)
  (r:al8 F S H e β)
  (h:G.natDegree<=2700)(g:wdeg 1048575 G<=W+13500*e)
  (k:tG (F.resultant G 1 2700) 1048575<=W+2700*H)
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
 rw[ul7.uzM (ubu F z) (ubu G z) P 2700 p.slope (natDegree_map_le.trans h) a,
  natDegree_mul (pow_ne_zero _ hn) n,natDegree_pow,hd] at d
 omega
lemma jdr{w W WF s q T H J d d1 e β:ℕ}{bonus:K->ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(f:R->I)
  (c:Finset I)(g:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)
  (wl: ∀ i∈c,∃ r,f r=i/\br r=g)
  (wj: ∀ i,b i≠0 ->
   ∃ r:R,f r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wg:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wy:Irreducible F)(o:F.natDegree=1)(wn:contactDeriv F=0)
  (_fweight:wdeg w F<=WF)(_hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ws: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wa: ∀ r,k (f r)=2)
  (we: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w (W+13500*e) s q T)(v:Aux K m k s 1 q T H)
  (E:resultant F (source q T u) 1 s≠0)
  (O:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (L: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (D: ∀ r,∀ l< br r,∀ j,2*m (f r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (U:Finset I)(S:Finset K)(A:K->K[X])(t:K[X])
  (p:auN F x y k U S A t H)
  (ww:w=1048575)(ss:s=2700)(r:al8 F S (WF-(w-1)) e β)
  (wz:(∀i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) ->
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
 have wm:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wm u
 have wo:F.coeff 1≠0:=by rw[<-o,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wy.ne_zero
 have wd (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[wg]
  have p:=u2Y wm hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (wg ▸ wo) (ws i) (L i)
  simpa only[G,source,UL] using p
 obtain⟨fp,mv,wc⟩:=wz wd
 have V (r:R):ahY Q (x (f r)) (y (f r)) (2*m (f r)+3*s):=by
  simpa only[UL,wa r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using wd (f r)
 have wA (i:I)(hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*g)∣Q:=by
  obtain⟨r,hr,hb⟩:=wl i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs wn Gi _ O (V r) (D r)
  rintro⟨a,h⟩
  exact we r (by simp[GU,h])
 have wh (r:R):C ((X:(Polynomial K)[X])-C (C (x (f r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs wn Gi _ O (V r) (D r)
  rintro⟨a,h⟩
  exact we r (by simp[GU,h])
 have M (r:R):al1 (x (f r)) (y (f r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (f r))):=by
  have h:=ws (f r)
  rw[wa r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form wm (x (f r)) (y (f r)) fc F wg h o wn quartic.le
 obtain⟨afx,count,safe⟩:=u1O.afx F q H height
  (fun r:R=>x (f r)) Finset.univ
  (fun r _=>u1O.cpE F _ _ (we r) (M r))
 have wt (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have wq:afx.card<=Fintype.card R*H:=by simpa only[Finset.card_univ] using count
 obtain⟨Q',qn,eq⟩:=a2h x c g Q E wA
 have ln:=bnv x c g
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at O
  rw[eq,natDegree_mul ln qn] at O
  omega
 have wi:tG Q' w+2*g*c.card<=W+s*(WF-(w-1)):=by
  have h:tG Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,b9V,add_comm] at h
  exact h
 refine⟨Q',afx,qn,qp,wq,u8K Q _ Q' E eq _ wt,wi,?_,?_⟩
 ·intro i wx
  have hr:=cpG x c g i (y i) Q Q' qn eq
  have ho:OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i):=by
   apply(aOZ E _ _ _).mp
   exact p.line s d d1 G fp i (m i) wx (wd i)
  omega
 ·intro z hz zS B pd wb N wf wp
  let P:=A z
  let n (i:I):=if i∈B then 2*m i else 2*b i
  have wv (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈B
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.al6 (x i) (y i) z P fc (decode (width q T) u)
     (akf (decode (alw q (T-H)) (v i))) (m i) (L i) (wg ▸ wb) ((N i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   obtain⟨r,hr,dR⟩:=wj i b0
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((N i).mpr eq)
   have wu:br r=b (f r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-wu]
   exact und.cpF F G (x (f r)) (y (f r)) z P s (br r)
    o.le Gs wb (M r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (wh r)
  have dG:(evalContact (ubu G z) P).natDegree<=W:=by
   subst w s
   exact iyy F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd wb
  have wr (i:I)(hk:k i=0):b i=0:=by
   by_contra hb
   obtain⟨r,hr,_⟩:=wj i hb
   have h:=wa r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS wb B m b N wf wr wv dG wp
  have wk:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s o.le Gs (by omega) z P wb vanish
  rw[eq,uiw.u89] at wk
  exact(mul_eq_zero.mp wk).resolve_left (b0l x c g z P)
end
end ProximityPrize.SubmissionBinaryLower.DC
end
section UnitGainShape68
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open dyi
open ulB (al8)
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
lemma jdC
  {o:Type} [Field o] [CharP o 2] [Fintype o]
  {D R':Type} [Fintype D] [DecidableEq D] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ}{bonus:o->ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:D ↪ o)(y:D->o[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:D->ℕ)(l:R'->D)(br:R'→ℕ)
  (R₀:Finset D)(extra:ℕ)
  (O: ∀ i∈R₀,∃ r,l r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,l r=i/\br r=b i)
  (fc:KerDIdx w WF 1->o[X])(F:ContactPoly (Polynomial o))
  (wd:F= ∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (N:Irreducible F)(B:F.natDegree=1)(V:contactDeriv F=0)
  (f:wdeg w F<=WF)(wf:w-1<=WF)
  (P:Irreducible (adY F))(wa:totalDegree F=5)
  (g:(F.coeff 1).natDegree=4)(M: ∀ j,(F.coeff j).natDegree<=5)
  (L: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (C: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (wg: ∀ r,k (l r)=2)(wh: ∀ r,GU (F.coeff 1) (x (l r))≠0)
  (U:Finset D)(S:Finset o)(c:o->o[X])(t:o[X])
  (p:auN F x y k U S c t H)
  (wi:T+s*H+H< Fintype.card o)(tr:t.natDegree< Fintype.card o)
  (wj:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(wc:s%2=0)
  {A:Type} [Fintype A](R:Finset D)(we:∀i∈R,h<=UL (m i) (k i) s)
  (wl:azj A F x y R S c t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575)(ss:s=2700)(jj:J=10870)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β)
  (G:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (l r)) s (br r) J (T+s*H))) +
    Fintype.card (Rows e (β*2700) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+13500*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+13500*e) s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial o))(E:Finset o),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.alk F (x i) (y i) 1≠0)->OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,z∈S -> ∀ (Az:Finset D),(c z).natDegree<=w->evalContact (ubu F z) (c z)=0 ->
    (∀ i,i∈Az↔(c z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0->i∈Az->(uht.alk F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*al6 (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q z (c z)=0:=by
 let JB:=(W+13500*e)/(w-1)
 have K:Fintype.card (akd Empty s JB T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have I:Fintype.card (alu Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wk:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (l r)) s (br r) J (T+s*H))) +
    Fintype.card (akd Empty s JB T H Empty.elim) +
    Fintype.card (Rows e (β*2700) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+13500*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+13500*e) s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s JB T H Empty.elim Empty.elim):=by
  rw[K,I,add_zero,add_zero]
  exact G
 obtain⟨e,law⟩:=p.jdA w W WF s q T J d d1 e β bonus h R wl hw B.le V f wf hy height
  wi tr wj qh sj wc ww ss jj lo r
 obtain⟨u,v,n,td,pr,re,_,ez⟩:=udj.fk7 hw hs hH (le_refl JB) x y hy k m l
  (Empty.elim:Empty->D) br Empty.elim fc F wd height N B V P wa M L C
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) e wk
 have wb:=udj.uq4 F (source q T u) s J (M 0) g.le td
 refine jdr (W:=W) hw hs x y l R₀ extra k m b br O marks
  fc F wd height N B V f wf g L wg wh
  u v n wb pr re U S c t p ww ss r ?_
 intro L
 exact law u td n wb (fun i hi a b hh=>L i a b (hh.trans_le (we i hi))) ez
