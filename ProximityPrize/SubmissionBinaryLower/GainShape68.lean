import ProximityPrize.SubmissionBinaryLower.BlockInfClear51
import ProximityPrize.SubmissionBinaryLower.TollShape68
set_option Elab.async false
set_option linter.all false
section UnitClearShape68
section
namespace ProximityPrize.SubmissionBinaryLower.DC.u3Z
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
 if k<=10789 then 5500*e else ((97945+extra-5*k)*e+4)/8
def index(E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows(e extra top:ℕ):=(Σk:Fin 19590,Fin (height e extra k))×Fin (top+1)
private def ant(e extra k:ℤ):=(2*(97949+extra)-5*(k-1))*k*e
lemma bF3(e extra:ℕ):
  2*(∑k∈Finset.range 19590,height e extra k)<=(167093300+2200*extra)*e:=by
 have p: ∑k∈Finset.range 10790,height e extra k=10790*(5500*e):=by
  calc
   _ = ∑ _k∈Finset.range 10790,5500*e:=by
     refine Finset.sum_congr rfl fun k b=>?_
     rw[Finset.mem_range] at b
     simp[height,show k<=10789 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 10790 19590,(height e extra k:ℤ)) <=
   ant e extra (19590:ℕ)-ant e extra (10790:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>ant e extra k) (show 10790<=19590 by decide),Finset.mul_sum]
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
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 10790<=19590 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
lemma byJ(e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((167093300+2200*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (bF3 e extra)
lemma bGc(e extra E H k a:ℕ)
  (d:1048575*k<=E)
  (f:E< a+1048575*k)
  (c:(a+H*k)%2=0)
  (cap:a+1048575*k<=E+11000*e)
  (b:10789< k->4*(a+1048575*k)<=4*E+(97945+extra-5*k)*e):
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
 ∀ L:ℕ,L<2200 -> ∃(u:K[X])(P R:K[X][X])(B:ℕ),u≠0 /\
  C u*Q=h^(2200-L)*P+R/\P.natDegree<=10789+extra+4*L /\
  Cap D B R/\B+(L+1)*e<=u.natDegree+E+21789*e
lemma bF7(h Q:K[X][X])(w e H E k a extra:ℕ)
  (g:0< e)(c:cd1 Q w (w+e) k a)
  (p:h.coeff 0≠0)(o:(h.coeff 0).natDegree=H)(n:Cap (w+e) H h)
  (v:a1Y h Q (w+e) E e extra)
  (q:k<=19589)(cap:a+(w+e)*k<=E+21789*e):
  4*(a+w*k)<=4*E+(97945+extra-5*k)*e:=by
 let σ:=E+21789*e-(a+(w+e)*k)
 have j:k*e<=19589*e:=Nat.mul_le_mul_right _ q
 have A:σ+(a+w*k)+k*e=E+21789*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have t:k*e<=(10789+extra)*e+4*σ:=by
  by_cases m:2200*e<=σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have s:L<2200:=(Nat.div_lt_iff_lt_mul g).mpr (by omega)
  have y:L*e<=σ:=Nat.div_mul_le_self _ _
  have x:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self _)
  obtain⟨u,P,R,B,un,ea,pc,rc,rb⟩:=v L s
  have l:(h^(2200-L)).coeff 0=(h.coeff 0)^(2200-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have f:(h^(2200-L)).coeff 0≠0:=by
   rw[l]
   exact pow_ne_zero _ p
  have d:((h^(2200-L)).coeff 0).natDegree=(2200-L)*H:=by
   rw[l,natDegree_pow,o]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have r:=eje _ _ Q _ u _ _ _ B _ _ c f d (n.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (r.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 97945,add_mul 10789] at *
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
  (d:wdeg (1048575+e) G<=W+21789*e)
  (c:totalDegree G<=10789):
  a1Y (F.coeff 1) (F.resultant G 1 2200) (1048575+e) (W+2200*H) e (β*2200):=by
 intro L l
 let B:=W+21789*e+2200*H+2200*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 2200 10789 B β L
   (C (t.u^2200)*(F.resultant G 1 2200)):=by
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
 refine⟨t.u^2200,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=2200*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
omit [CharP K 2] in
lemma bHj(G:K[X][X][X])(W e:ℕ)
  (m:wdeg 1048575 G<=W+11000*e)(g:totalDegree G<=10789):
  wdeg (1048575+e) G<=W+21789*e:=by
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
 have c:a+j*1048575+l*1048574<=W+11000*e:=w
 clear*-c b
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add c b
 rw[add_assoc W,<-add_mul 11000] at h
 convert h using 1
 ac_rfl
private lemma fnP(F:K[X][X][X])(R:K[X][X])(W H e β:ℕ)
  (v:1048575*19589<=W+2200*H)(q:0< e)
  (p:bo3 F H e β)
  (m:Cap 1048575 (W+2200*H+11000*e) R)
  (t:R.natDegree<=19589)
  (b:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0)
  (d:Cap (1048575+e) (W+2200*H+21789*e) R)
  (u:a1Y (F.coeff 1) R (1048575+e) (W+2200*H) e (β*2200)):
  Cap 1048575 (W+2200*H) R:=by
 by_contra l
 obtain⟨k,a,c,n,_⟩:=dxA R _ _ _ q l
 have s:=(le_natDegree_of_ne_zero c.nz).trans t
 have g:=m k c.nz
 have f:=d k c.nz
 rw[c.deg] at g f
 have h:=agX _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 b
 have o:=bF7 _ R _ _ _ _ _ _ _ q c p.hn p.hd p.hc u s f
 obtain⟨j,eq⟩:=bGc e (β*2200) (W+2200*H) H k a (by omega) n h g (fun _=>o)
 have r:(R.coeff k).coeff (index (W+2200*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at r
 exact leadingCoeff_ne_zero.mpr c.nz r
lemma bF4(F G:K[X][X][X])(W H e β:ℕ)
  (m:1048575*19589<=W+2200*H)(h:0< e)
  (p:bo3 F H e β)(R:K[X][X])(f:R=F.resultant G 1 2200)
  (l:wdeg 1048575 G<=W+11000*e)(g:totalDegree G<=10789)
  (c:Cap 1048575 (W+2200*H+11000*e) R)
  (n:R.natDegree<=19589)
  (a:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0):
  Cap 1048575 (W+2200*H) R:=by
 have w:=bHj G W e l g
 have b:Cap (1048575+e) (W+2200*H+21789*e) R:=by
  apply Cap.cQK
  have d:=uu4 F G (1048575+e) _ _ 1 2200 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[f]
  omega
 obtain⟨t⟩:=p.shift
 refine fnP F R W H e β m h p c n a z b ?_
 rw[f]
 exact truncate F G W H e β t p.hc p.hy w g
end
section
def check(E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*2200) top->K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
lemma row_zero(Q:Tri K)(E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (z:K)(k:Fin 19590)(j:Fin (height e (β*2200) k)):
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
  (q:1048575*19589<=W+2200*H)(m:many F H e β top)
  (p:F.natDegree<=1)(h:contactDeriv F=0)
  (j:G.natDegree<=2200)(dg:contactDeriv G=0)
  (n:wdeg 1048575 G<=W+11000*e)(l:totalDegree G<=10789)
  (Q:Tri K)(d:Q=F.resultant G 1 2200)
  (r:Q.natDegree<=19589)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (a:tG Q 1048575<=W+2200*H+11000*e)
  (test:check (W+2200*H) H e β top Q=0):
  tG Q 1048575<=W+2200*H:=by
 by_cases zero:e=0
 ·simpa only[zero,mul_zero,add_zero] using a
 obtain⟨S,sz,g⟩:=m.resolve_left zero
 refine dxD Q S _ _ _ sz zz ?_
 intro z o
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=ccT Q z _ _ a
 have b:(specialize Q z).natDegree<=19589:=natDegree_map_le.trans r
 have f:=cuk F G 2200 p j h dg (by decide) z
 rw[<-d] at f
 exact bF4 (ubu F z) (ubu G z) W H e β q (by omega) (g z o)
  (specialize Q z) (by rw[d,aQ8])
  (urK.uzR _ _ _ n z) (dx1 G z _ l) c b f t
end
end
end
end ProximityPrize.SubmissionBinaryLower.DC.u3Z
end
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open u3Z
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
lemma leK[Fintype K]{E:Type}(w W WF s q T J d b e β:ℕ)(bonus:K->ℕ)(h:ℕ)
  (R:Finset ι)(z:azj E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w)(V:F.natDegree<=1)(M:contactDeriv F=0)
  (a:wdeg w F<=WF)(v:w-1<=WF)
  (hy:∀i,(y i).natDegree<=q)(N:mixed q F<=H)
  (n:T+s*H+H< Fintype.card K)(tr:t.natDegree< Fintype.card K)
  (o:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(g:s%2=0)
  (ww:w=1048575)(ss:s=2200)(jj:J=10789)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β):
  ∃A:afD K w (W+11000*e) s q T→ₗ[K] (Rows e (β*2200) (T+s*H)⊕E⊕p.aBU s J (T+s*H) d b->K),
   ∀u:afD K w (W+11000*e) s q T,totalDegree (source q T u)<=J ->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<=J+4*s ->
   (∀i∈R,ahY (F.resultant (source q T u) 1 s) (x i) (y i) h) ->
   A u=0->bsf F (source q T u) x y k U S P t s d b/\bBb x S P t bonus F (source q T u) /\
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)):=by
 obtain⟨av,lv⟩:=z
 obtain⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q V M hy N n tr o qh sj g
 let c:Tri K→ₗ[K] (Rows e (β*2200) (T+s*H)->K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine⟨(stack c (stack av at₁)).comp (raw F w (W+11000*e) s q T),?_⟩
 intro u td qn D C f
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain⟨tc,tx⟩:=byT c (stack av at₁) Q f
 obtain⟨tv,tt⟩:=byT av at₁ Q tx
 obtain⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have wt:=DG.uv9 F G q H T s N gz
 have L (i j:ℕ):((Q.coeff i).coeff j).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:tG Q w<=W+s*(WF-(w-1)):=by
  have B:tG Q w<=W+s*(WF-(w-1))+11000*e:=by
   rw[add_right_comm]
   simpa only[one_mul] using uu4 F G w WF (W+11000*e) 1 s a gw (by simpa using v)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact bG5 F G W (WF-(1048575-1)) e β (T+2200*H) lo m V M gs dg gw td Q rfl D L B tc
 refine⟨lt G gs dg td Q rfl qn D L wt tt,lv G gs dg Q rfl D L ?_ C tv,h⟩
 intro j
 by_cases O:Q.coeff j=0
 ·simp[O]
 exact Nat.le_sub_of_add_le ((ukg Q w j O).trans h)
end auN
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end
end UnitClearShape68
section UnitGainShape68
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open u3Z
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
lemma lko
  {o:Type} [Field o] [CharP o 2] [Fintype o]
  {D R':Type} [Fintype D] [DecidableEq D] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ}{bonus:o->ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:D ↪ o)(y:D->o[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:D->ℕ)(l:R'->D)(br:R'→ℕ)
  (R₀:Finset D)(extra:ℕ)
  (V: ∀ i∈R₀,∃ r,l r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,l r=i/\br r=b i)
  (fc:KerDIdx w WF 1->o[X])(F:ContactPoly (Polynomial o))
  (wf:F = ∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (P:Irreducible F)(B:F.natDegree=1)(wb:contactDeriv F=0)
  (f:wdeg w F<=WF)(wh:w-1<=WF)
  (wa:Irreducible (adY F))(wc:totalDegree F=5)
  (g:(F.coeff 1).natDegree=4)(O: ∀ j,(F.coeff j).natDegree<=5)
  (N: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (C: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (wi: ∀ r,k (l r)=2)(wj: ∀ r,GU (F.coeff 1) (x (l r))≠0)
  (U:Finset D)(S:Finset o)(c:o->o[X])(t:o[X])
  (p:auN F x y k U S c t H)
  (wk:T+s*H+H< Fintype.card o)(tr:t.natDegree< Fintype.card o)
  (wl:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(we:s%2=0)
  {A:Type} [Fintype A](R:Finset D)(wg:∀i∈R,h<=UL (m i) (k i) s)
  (wn:azj A F x y R S c t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575)(ss:s=2200)(jj:J=10789)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β)
  (G:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (l r)) s (br r) J (T+s*H))) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+11000*e) s q T J) +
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
 let JB:=(W+11000*e)/(w-1)
 have M:Fintype.card (akd Empty s JB T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have L:Fintype.card (alu Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wm:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (l r)) s (br r) J (T+s*H))) +
    Fintype.card (akd Empty s JB T H Empty.elim) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s JB T H Empty.elim Empty.elim):=by
  rw[M,L,add_zero,add_zero]
  exact G
 obtain⟨e,law⟩:=p.leK w W WF s q T J d d1 e β bonus h R wn hw B.le wb f wh hy height
  wk tr wl qh sj we ww ss jj lo r
 obtain⟨u,v,n,td,pr,re,_,ez⟩:=udj.fk7 hw hs hH (le_refl JB) x y hy k m l
  (Empty.elim:Empty->D) br Empty.elim fc F wf height P B wb wa wc O N C
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) e wm
 have wd:=udj.uq4 F (source q T u) s J (O 0) g.le td
 refine hHj (W:=W) hw hs x y l R₀ extra k m b br V marks
  fc F wf height P B wb f wh g N wi wj
  u v n wd pr re U S c t p ww ss r ?_
 intro N
 exact law u td n wd (fun i hi a b hh=>N i a b (hh.trans_le (wg i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace uiv
open DC.u3Z
section
def uky(q H e β:ℕ):ℤ:=
 (167093300+4840000*(β:ℤ))*e*(460000000*q+2200*H+1)
def ula(q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(460000000*q+2200*H+1)
def uhF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d e β:ℕ):ℤ:=
 RF q (W+11000*e) WF H n₀ n₁ n₃ a b M dt o d
  + 2*ula q H M dt β-uky q H e β
def cx2(d o:ℕ):ℕ:=
 if o=5 then 13085184844+633423583*d else if o=4 then 10058396844+596796102*d else if o=3 then 9064961644+584774437*d else 5668933922+543679045*d
def ugR(t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 31962990000000+121346493*n₃+(if 2<=o then cx2 d o else 5571797544*o+542502890*d) <
 100000000*t+130003752*n₀+125922976*n₁+513061465*L+230849054*M+190561562*dt+91946*B+
  (if β=0 then 226996932*e+15568622*dt+41550754*M else 204273130*e+10000000*M)
lemma u7U(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c M dt o d e β:ℕ)
  (n:0<q)(m:5*q<=H)(l:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ b c M dt o d e β:=by
 have j:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β =
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β:=by
  unfold uhF RF ula uky uhE Ka agh
  push_cast;ring
 by_contra! f
 have k:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) f
 have g:0<=(H:ℤ)-5*q:=by omega
 have h:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg g p1.le;omega
end
section
private lemma cqf(q o d n₀:ℕ):
  amx q o d n₀<=(q:ℤ)*(97996242*((if 2<=o then cx2 d o else 5571797544*o+542502890*d:ℕ):ℤ)+1000000000):=by
 unfold amx
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
 by_cases a:2<=o
 ·simp only[a,↓reduceIte]
  unfold cx2 DC.Graph.k76
  split_ifs<;>push_cast<;>linarith
 ·simp only[a,↓reduceIte];push_cast;linarith
lemma u7B
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (l:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+382*(a:ℤ)+5580*L+1400*n₃+10200*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ a b M dt o d e β:=by
 have k:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have h:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 1 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,k] at c ⊢
   have j:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at j
   linarith)
lemma u7A
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (l:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+382*(a:ℤ)+5580*L+1400*n₃+10200*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ a b M dt o d e β:=by
 have k:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have h:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 1 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,k] at c ⊢
   have j:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at j
   linarith)
end
section
lemma u7D
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (l:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+382*(a:ℤ)+5580*L+1400*n₃+10200*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ a b M dt o d e β:=by
 have k:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have h:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 2 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,k] at c ⊢
   have j:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at j
   linarith)
lemma u7C
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (l:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+382*(a:ℤ)+5580*L+1400*n₃+10200*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ a b M dt o d e β:=by
 have k:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have h:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 2 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,k] at c ⊢
   have j:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at j
   linarith)
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
def aUI(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)(β:ℕ):Prop:=
 (Fintype.card (p.aBU 2200 10789 (460000000*q+2200*mixed q f.F) 6390 8700):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β <=
  agh q (mixed q f.F) (count f.k 0) U.card t.natDegree
lemma u8B(j:q=1\/q=2)(l:5242874<=f.WF)(U:Finset I)(L dt B o d e β:ℕ)(h:β<=1)
  (height:mixed q f.F<=42*q)(g:5*q<=mixed q f.F)
  (c:ℕ)(a:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c=2097152)
  (b:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=7200*A48-1+382*((regular f).card:ℤ)+5580*L+
   1400*(count f.k 3:ℤ)+10200*U.card+8800*dt+B:=by
  have m:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) g height
 ·rcases j with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
 ·rcases j with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
