import ProximityPrize.SubmissionBinaryLower.FourthBills78
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4400
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
local notation "K" => BinaryIRSProfile.Field
omit [CharP F 2] [IsAlgClosed F] in
private lemma sum_bound (P:F[X])(s:Finset F):
  (∑ x∈s,mult x P)<=(P.natDegree:ℤ):=by
 simpa only[mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (uj9 P s))
omit [CharP F 2] in
private lemma sum_exact (P:F[X])(s:Finset F)(a:P.roots.toFinset ⊆ s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only[mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=> (n:ℤ)) (ujo P s a)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private lemma sum_mark (a s:Finset F):
  (∑ x∈s,(if x∈a then 1 else 0:ℤ))<=(a.card:ℤ):=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one];have b:(s.filter fun x=> x∈a) ⊆ a:=fun x hx=> (Finset.mem_filter.mp hx).2;have c:=Finset.card_le_card b;omega
open Jet73
set_option maxHeartbeats 16000000 in
theorem uCN7 (M:F[X]) (mdegree:M.natDegree=2097152) (δ L O E a A B:F[X]) (μ:F) (marked:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (lin:∀n, (M).coeff n≠0 -> ∃r:ℕ, n=2^r) (one:(M).coeff 1≠0)
  (pell:C μ*a*E=A^4+M*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.Band t L.natDegree marked.card v)
  (budgetPoly:F[X]) (bh:2*(budgetPoly.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (hH:A^2=δ*O^2*(a*L*budgetPoly).derivative)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P-> mult x P=1/\1<=mult x B /\
   3+mult x O<=mult x E/\mult x (M)=1/\1<=mult x a /\ 2*mult x a+2*mult x O<=mult x E)
  (sites: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x budgetPoly /\
   Site (mult x δ) h (mult x E) (mult x (M)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 let R:=C μ*a*E
 let H:=a*L*budgetPoly
 let J:=jH (jetK A B R) H
 let s:=δ.roots.toFinset ∪ O.roots.toFinset ∪ P.roots.toFinset ∪ E.roots.toFinset ∪ A.roots.toFinset ∪ B.roots.toFinset ∪ J.roots.toFinset
 have ds:=sum_exact δ s (by intro x hx;simp only [s,Finset.mem_union,hx,true_or,or_true])
 have os:=sum_exact O s (by intro x hx;simp only [s,Finset.mem_union,hx,true_or,or_true])
 have ps:=sum_exact P s (by intro x hx;simp only [s,Finset.mem_union,hx,true_or,or_true])
 have ese:=sum_exact E s (by intro x hx;simp only [s,Finset.mem_union,hx,true_or,or_true])
 have sue:=sum_exact A s (by intro x hx;simp only [s,Finset.mem_union,hx,true_or,or_true])
 have es:=sum_bound E s
 have ms:=sum_mark marked s
 have su:=sum_bound A s
 have ls:=sum_bound L s
 have tr (x:F):Site.u3k (mult x B) (mult x O) (mult x E) (mult x (M)) (mult x a) (mult x P):=
  (uABH x P).eq_or_lt.imp Eq.symm (fun h=>by
   obtain ⟨u,b,c,d,e,_⟩:=triple x h
   exact ⟨u,b,c,d,e⟩)
 have extra (x:F) (h:mult x P=1):2*mult x a+2*mult x O<=mult x E:=
  (triple x (by clear * - h;omega)).2.2.2.2.2
 have domAux (x:F) (_:x∈s):(mult x δ+2*mult x O)<=mult x A:=by
  obtain ⟨h,r,y,hZ,p⟩:=sites x
  exact p.dom73
 have dom:=Finset.sum_le_sum domAux
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,degP] at dom
 have remAux (x:F) (_:x∈s):5*(mult x δ+2*mult x O)+12*mult x P<=4*mult x A+4*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
  obtain ⟨h,r,y,hZ,p⟩:=sites x
  exact p.rem73 (tr x)
 have rem:=Finset.sum_le_sum remAux
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,degP] at rem
 obtain ⟨small,nw,nk,final⟩:=Jet73.gate cap top upper mark (Int.natCast_nonneg _)
  (dom.trans su) (by linarith only [rem,es,ms,ls,su])
 have ma:=mul_ne_zero (C_ne_zero.mpr mn) aa
 have rn:R≠0:=mul_ne_zero ma en
 have rd:(R.natDegree:ℤ)<=t+(E.natDegree:ℤ):=by
  unfold R
  rw[natDegree_mul ma en,natDegree_mul (C_ne_zero.mpr mn) aa,natDegree_C]
  clear * - ad;omega
 have rv (x:F):mult x R=mult x a+mult x E:=by
  unfold R
  rw[mult_mul _ ma en,mult_mul _ (C_ne_zero.mpr mn) aa,mult_C,zero_add]
 have nn:M≠0:=by intro z;apply one;rw[z,coeff_zero]
 have pc (x:F):Site.uADE (mult x (M)) (mult x a) (mult x E) (mult x A) (mult x B):=by
  have h:=uA9H x rn (pow_ne_zero 4 an) (mul_ne_zero nn (pow_ne_zero 4 bn)) pell
  rw[rv,mult_pow _ an,mult_mul _ nn (pow_ne_zero 4 bn),mult_pow _ bn] at h
  exact ⟨h.2,h.1⟩
 obtain ⟨bBound,sdeg,sdeg75,c,c2⟩:=Jet73.prep lin one (show R=A^4+M*B^4 from pell) bn
 have main:2097152+4*B.natDegree<=4*A.natDegree:=by
  have eq:M*B^4=R-A^4:=by unfold R;rw[pell,add_sub_cancel_left]
  have bd:=natDegree_sub_le R (A^4)
  rw[<-eq,natDegree_mul nn (pow_ne_zero _ bn),mdegree,natDegree_pow,natDegree_pow] at bd
  have lt:=final
  clear * - lt rd bd
  omega
 have der78:4*(A.natDegree:ℤ)+1<=2097152+t+E.natDegree:=by
  have eq:A^4=R-M*B^4:=by unfold R;rw[pell,add_sub_cancel_right]
  have bd:=natDegree_sub_le R (M*B^4)
  rw[<-eq,natDegree_mul nn (pow_ne_zero _ bn),mdegree,natDegree_pow,natDegree_pow] at bd
  clear * - bBound rd bd
  omega
 have flat:hasseD 1 A B=0:=by
  by_contra nz
  have firstAux (x:F) (_:x∈s):2*(mult x δ+2*mult x O)+2*mult x P<=(if x∈marked then 1 else 0:ℤ)+mult x budgetPoly+2*mult x (hasseD 1 A B):=by
   obtain ⟨h,r,y,hZ,p⟩:=sites x
   rw[<-hZ]
   exact p.first78 (tr x) (pc x) (extra x) (uABH _ _) (Jet73.w_order x A B 1 nz)
  have first:=Finset.sum_le_sum firstAux
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,degP] at first
  have top1:=sum_bound (hasseD 1 A B) s
  have zs := sum_bound budgetPoly s
  have deg1 := sdeg75 1
  specialize small _ bh
  linarith only [first,small,top1,deg1,rd,ms,main,zs]
 have parity (x:F):=(Jet73.pair x an bn flat)
 have wn:hasseD 2 A B≠0:=by
  intro z
  have wzAux (x:F) (_:x∈s):12*(mult x δ+2*mult x O)+24*mult x P<=10*mult x A+8*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
   obtain ⟨h,r,y,hZ,p⟩:=sites x
   exact p.uD1z (tr x) (pc x) (parity x) (Jet73.w_zero x an bn z)
  have wz:=Finset.sum_le_sum wzAux
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,degP] at wz
  linarith only[wz,nw,su,es,ms,ls]
 let G:=B*R^2
 have gn:G≠0:=mul_ne_zero bn (pow_ne_zero 2 rn)
 have gf:(A*G).derivative=0:=Jet73.flat_prod R flat
 have gv (x:F):mult x G=mult x B+2*(mult x a+mult x E):=by
  unfold G;rw[mult_mul _ bn (pow_ne_zero 2 rn),mult_pow _ rn,rv];norm_num
 have kn:Jet73.knot (C c^2) A G≠0:=by
  intro z
  have kzAux (x:F) (_:x∈s):20*(mult x δ+2*mult x O)+34*mult x P<=16*mult x A+6*mult x E+7*(if x∈marked then 1 else 0:ℤ)+mult x budgetPoly:=by
   obtain ⟨h,r,y,hZ,p⟩:=sites x
   rw[<-hZ]
   refine p.off78 (tr x) (pc x) (parity x) (extra x) ?_ ?_ ?_ ?_ ?_
   .rw[<-gv];exact fun h=>Jet73.knot_ne x an gn gf _ h z
   .rw[<-gv];exact fun h=>Jet73.uA2n x an gn gf _ (.inl h) z
   .rw[<-gv];exact fun h=>Jet73.uA2n x an gn gf _ (.inr h) z
   .rw[<-gv];exact fun h=>Jet73.knot76 x an gn gf _ (.inl h) z
   .rw[<-gv];exact fun h=>Jet73.knot76 x an gn gf _ (.inr h) z
  have kz:=Finset.sum_le_sum kzAux
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,degP] at kz
  have zs:=sum_bound budgetPoly s
  specialize nk _ bh
  linarith only[kz,nk,su,es,ms,zs]
 have dk:4*(Jet73.knot (C c^2) A G).natDegree<=4*A.natDegree+4*B.natDegree+9*R.natDegree:=
  Jet73.uBkv c A B R c2 sdeg75
 have sw:=sdeg75 2
 have cutB:4*((hasseD 2 A B).natDegree:ℤ)+2097152<=4*A.natDegree+t+E.natDegree:=by
  clear * - main sw rd;omega
 have cutZ:4*((Jet73.knot (C c^2) A G).natDegree:ℤ)+2097152<=8*A.natDegree+9*(t+E.natDegree):=by
  clear * - main dk rd;omega
 have bd2:=sum_bound (hasseD 2 A B) s
 have bd4:=sum_bound (Jet73.knot (C c^2) A G) s
 have bs:=sum_exact B s (by intro x hx;simp only [s,Finset.mem_union,hx,true_or,or_true])
 have zs:=sum_bound budgetPoly s
 let f:=M.coeff 2/M.coeff 1
 let g:=M.coeff 4/M.coeff 1
 let W:=Jet73.hank f g (Jet73.jetU A B) (R^2)
 obtain ⟨ch,id⟩:=Jet73.derive78 f g lin one rfl rfl an bn rn pell flat
 apply Jet73.last78 cap upper mark cutB cutZ bh der78
 by_cases nz:W≠0
 · left
   have sd:=Jet73.hankDegree M A B R f g lin one rfl rfl an bn rn pell flat sdeg75
   rw[natDegree_mul an (pow_ne_zero _ bn),natDegree_pow] at sd
   have bw:=sum_bound W s
   have fee:2*(W.natDegree:ℤ)≤9*(t+E.natDegree)+8*A.natDegree+84*B.natDegree:=by
    clear * - sd rd
    dsimp [W,Jet73.jetU];omega
   have pay (x:F) (_:x∈s):
      31837*(mult x δ+2*mult x O)+99999*mult x P≤
       11582*(if x∈marked then 1 else 0:ℤ)+3378*mult x A+11582*mult x budgetPoly+
       14233*mult x (hasseD 2 A B)+3378*(5*mult x A+16*mult x B+
       (mult x W-8*(mult x A+7*mult x B))):=by
    obtain ⟨h,r,y,hZ,p⟩:=sites x
    rw[←hZ]
    have bill:=Jet73.wedgeBill78 x f g an bn rn ch.hp id nz
    dsimp only at bill
    rw[rv] at bill
    exact p.local78x1 (tr x) (pc x) (parity x) (extra x) (Jet73.w_order x A B 2 wn)
      (Jet73.w_mod4 x an bn flat wn) bill.1 bill.2.1 bill.2.2.1 bill.2.2.2
   have total:=Finset.sum_le_sum pay
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ds,os,ps,sue,bs,degP] at total
   linarith only[total,ms,zs,bd2,bw,fee,main]
 right
 have flatW:wedge78 f g (jetP A B R)=0:=id.trans (mul_eq_zero_of_right _ (not_ne_iff.mp nz))
 have jnz:δ*O^2*H.derivative≠0:=fun hx=>pow_ne_zero 2 an (hH.trans hx)
 have dn:=right_ne_zero_of_mul jnz
 have dn0:=left_ne_zero_of_mul jnz
 have δn:=left_ne_zero_of_mul dn0
 have onz:O≠0:=by clear * - dn0;intro z;rw[z,zero_pow (by decide),mul_zero] at dn0;exact dn0 rfl
 have hn:H≠0:=fun eq=>dn ((congrArg derivative eq).trans (map_zero _))
 have aln:a*L≠0:=left_ne_zero_of_mul (show a*L*budgetPoly≠0 from hn)
 have ln:=right_ne_zero_of_mul aln
 have budgetn:=right_ne_zero_of_mul (show a*L*budgetPoly≠0 from hn)
 have dv (x:F):2*mult x A=mult x δ+2*mult x O+mult x H.derivative:=by
  have r:=congrArg (mult x) hH
  rw[mult_pow x an,mult_mul x dn0 dn,mult_mul x δn (pow_ne_zero 2 onz),mult_pow x onz] at r
  exact r
 have hv (x:F) (h:ℤ) (hx:h+mult x L=mult x budgetPoly):
   mult x H=mult x a+2*mult x L+h:=by
  unfold H
  rw[mult_mul x aln budgetn,mult_mul x aa ln,←hx];ring
 let Zbill:=j2 f J
 have auxZ (x:F):
   (2*mult x A+mult x B+2*(mult x a+mult x E)-4≤mult x (knot (C c^2) A G)) ∧
   ((mult x B+2*(mult x a+mult x E)-mult x A)%8≠0 ∨
    2*mult x A+mult x B+2*(mult x a+mult x E)≤mult x (knot (C c^2) A G)) ∧
   ((mult x B+2*(mult x a+mult x E)-mult x A)%8≠2 ∨
    2*mult x A+mult x B+2*(mult x a+mult x E)-2≤mult x (knot (C c^2) A G)):=by
  have sym:=knot_sym x an gn gf _ kn
  obtain ⟨z0,z2⟩:=knotMod78 x an gn gf _ kn
  rw[gv] at sym z0 z2
  clear * - sym z0 z2
  omega
 by_cases zn:Zbill≠0
 · left
   have bnZ:=sum_bound Zbill s
   have eqJ:=sum_exact J s (by intro x hx;simp only [s,Finset.mem_union,hx,true_or,or_true])
   have degZ:(Zbill.natDegree:ℤ)≤J.natDegree:=by
    have eq:Zbill=hasseDeriv 4 J:=(jHfacts ch H).2.2.2
    have hh:=uAGd 4 J
    rw[eq];clear * - hh;omega
   have pay (x:F) (_:x∈s):
      4*(39316*(mult x δ+2*mult x O)+99999*mult x P)≤
      4*(7532*mult x E+10001*(if x∈marked then 1 else 0:ℤ)+17047*mult x L+
       17963*mult x A+7532*mult x budgetPoly+5649*mult x (hasseD 2 A B)+4199*mult x (knot (C c^2) A G))+
      7530*(mult x Zbill-mult x J):=by
    obtain ⟨h,r,y,hZ,p⟩:=sites x
    rw[←hZ]
    obtain ⟨m4,pay,_⟩:=scaleBill78 x an bn rn hn dn wn one ch flatW p.node.2 p.low p.disj
     (dv x) (hv x h hZ) (rv x)
    obtain ⟨lo,mid,up⟩:=pay zn
    obtain ⟨sy,t0,t2⟩:=auxZ x
    exact p.local78x2 (tr x) (pc x) (parity x) (extra x) (w_order x A B 2 wn)
      (uABH _ _) sy t0 t2 m4 lo mid up
   have total:=Finset.sum_le_sum pay
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ds,os,ps,sue,ese,degP,eqJ] at total
   linarith only[total,bnZ,degZ,ms,ls,zs,bd2,bd4]
 right
 have pay (x:F) (_:x∈s):
    26219*(mult x δ+2*mult x O)+99999*mult x P+11815*mult x E+9721*mult x A≤
     7630*(if x∈marked then 1 else 0:ℤ)+27074*mult x L+19446*mult x budgetPoly+
     17973*mult x (hasseD 2 A B)+7470*mult x (knot (C c^2) A G):=by
  obtain ⟨h,r,y,hZ,p⟩:=sites x
  rw[←hZ]
  obtain ⟨_,_,pay⟩:=scaleBill78 x an bn rn hn dn wn one ch flatW p.node.2 p.low p.disj
    (dv x) (hv x h hZ) (rv x)
  obtain ⟨m8,nok⟩:=pay (not_ne_iff.mp zn)
  obtain ⟨sy,t0,t2⟩:=auxZ x
  have rr:=arBound78 x lin one (show R=A^4+M*B^4 from pell) bn
  rw[rv] at rr
  exact p.local78x3 (tr x) (pc x) (parity x) (extra x) (w_order x A B 2 wn)
    (uABH _ _) sy t0 t2 rr m8 nok
 have total:=Finset.sum_le_sum pay
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,sue,ese,degP] at total
 linarith only[total,ms,ls,zs,bd2,bd4]

lemma uCN8 (i:K →+* F)(T₀:K[X])(f:IsLinearized T₀ /\ T₀.coeff 1≠0)(d:T₀.natDegree=2097152)(δ L O E a A B:F[X])(μ:F)(c:Finset F)(o:A≠0)(q:B≠0)(m:a≠0)(s:E≠0)(z:μ≠0)(l:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}(cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)(top:2*T<=t+(L.natDegree:ℤ))(n:(a.natDegree:ℤ)<=t)(upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)(k:Jet73.Band t L.natDegree c.card v)(b:F[X])(p:2*(b.natDegree:ℤ)+T<=2*t+2*L.natDegree)(w:A^2=δ*O^2*(a*L*b).derivative)(P:F[X])(j:(P.natDegree:ℤ)=v)(e:∀x:F,0<mult x P-> mult x P=1/\1<=mult x B /\
   3+mult x O<=mult x E/\mult x (T₀.map i)=1/\1<=mult x a /\ 2*mult x a+2*mult x O<=mult x E)(g: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x b /\
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈c then 1 else 0)):
  False:=by
 have base:=Jet73.moveLin i T₀ f
 exact uCN7 (T₀.map i) (by rw[natDegree_map];exact d) δ L O E a A B μ c o q m s z base.1 base.2
  l cap top n upper k b p w P j e g
lemma uD0b (R:K[X] -> Prop)(h:∀T₀:K[X],IsLinearized T₀ /\ T₀.coeff 1≠0 -> R T₀): R Ndom:=
 by
  have g (k:ℕ) (hk:k<=21):R (subDomPoly k hk):=
   h _ (uzT k hk)
  exact Eq.mp (congrArg R upX) (g 21 le_rfl)
def uAol (i:K →+* F)(T₀:K[X]):Prop:=
 ∀ (δ L O E a A B:F[X]) (μ:F) (marked:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.Band t L.natDegree marked.card v)
  (budgetPoly:F[X]) (bh:2*(budgetPoly.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (hH:A^2=δ*O^2*(a*L*budgetPoly).derivative)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P-> mult x P=1/\1<=mult x B /\
   3+mult x O<=mult x E/\mult x (T₀.map i)=1/\1<=mult x a /\ 2*mult x a+2*mult x O<=mult x E)
  (sites: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x budgetPoly /\
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)),False
lemma uAHq (i:K →+* F) : uAol i Ndom:=by refine uD0b (fun M=> M.natDegree=2097152 -> uAol i M) ?_ ucP.udu;intro T₀ u md;exact @uCN8 F _ _ _ i T₀ u md
end
