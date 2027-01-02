import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb NQ
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
section ResultantExpand2
private lemma lNF {L:Type*} [Field L] [CharP L 2] (r:L) :
  Polynomial.expand L 2 (X-C (r^2))=(X-C r)^2:=by
 have a:(2:Polynomial L)=0:=by
  rw[show (2:Polynomial L)=C (2:L) by
   rw[show (2:Polynomial L)=1+1 by ring,show (2:L)=1+1 by ring,map_add,map_one],
   CharTwo.two_eq_zero,map_zero]
 rw[map_sub,Polynomial.expand_X,Polynomial.expand_C]
 calc
  X^2-C (r^2)=X^2-2*X*C r+C (r^2):=by
    rw[a,zero_mul,zero_mul,sub_zero,CharTwo.sub_eq_add]
  _=(X-C r)^2:=by rw[map_pow];ring
private lemma mHh {R:Type*} [CommRing R] [CharP R 2] (a b:R) :
  (a+b)^2=a^2+b^2:=by
 have c:(2:R)=0:=CharTwo.two_eq_zero
 calc
  (a+b)^2=a^2+2*a*b+b^2:=by ring
  _=a^2+b^2:=by rw[c];ring
private lemma hBL {R:Type*} [CommRing R] (p:R[X]) :
  (Polynomial.expand R 2 p).natDegree<=2*p.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n b
 rw[Polynomial.coeff_expand (by norm_num:0<2)]
 split_ifs with a
 ·exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
 ·rfl
private lemma hBK {R:Type*} [CommRing R] [IsDomain R] (p:R[X]) :
  (Polynomial.expand R 2 p).natDegree=2*p.natDegree:=by
 by_cases a:p=0
 ·simp[a]
 ·rw[Polynomial.natDegree_expand,mul_comm]
theorem fvt {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (Pe Po G:R[X]) (o v:ℕ)
  (wb:2*Pe.natDegree<=o) (wc:2*Po.natDegree+1<=o) (hG:G.natDegree=v) :
  Polynomial.resultant (Polynomial.expand R 2 Pe+X*Polynomial.expand R 2 Po)
    (Polynomial.expand R 2 G) o (2*v) =
   Polynomial.resultant (Pe^2+X*Po^2) G o v:=by
 by_cases V:G=0
 ·subst V;subst hG;simp
 let K:=FractionRing R
 have i:Function.Injective (algebraMap R K):=IsFractionRing.injective R K
 haveI:CharP K 2:=charP_of_injective_ringHom i 2
 let E:K[X]:=G.map (algebraMap R K)
 let L:=(E*Polynomial.expand K 2 E).SplittingField
 have W:Function.Injective (algebraMap K L):=(algebraMap K L).injective
 haveI:CharP L 2:=charP_of_injective_ringHom W 2
 let φ:R →+* L:=(algebraMap K L).comp (algebraMap R K)
 have y:Function.Injective φ:=W.comp i
 apply y
 rw[<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 rw[Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X,
  Polynomial.map_expand,Polynomial.map_expand,Polynomial.map_expand]
 set pe:L[X]:=Pe.map φ
 set D:L[X]:=Po.map φ
 set g:L[X]:=G.map φ
 have d:g≠0:=(Polynomial.map_ne_zero_iff y).mpr V
 have B:g.natDegree=v:=by
  dsimp[g];rw[Polynomial.natDegree_map_eq_of_injective y,hG]
 have m:2*pe.natDegree<=o:=by
  dsimp[pe];rw[Polynomial.natDegree_map_eq_of_injective y];exact wb
 have F:2*D.natDegree+1<=o:=by
  dsimp[D];rw[Polynomial.natDegree_map_eq_of_injective y];exact wc
 set f:L[X]:=Polynomial.expand L 2 pe+X*Polynomial.expand L 2 D
 set H:L[X]:=pe^2+X*D^2
 have t:f.natDegree<=o:=by
  refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact(hBL pe).trans m
  ·by_cases x:D=0
   ·simp[x]
   ·refine(Polynomial.natDegree_mul_le).trans ?_
    have h1:(X:L[X]).natDegree=1:=Polynomial.natDegree_X
    have h2:=hBL D
    omega
 have s:H.natDegree<=o:=by
  refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact(Polynomial.natDegree_pow_le).trans m
  ·by_cases x:D=0
   ·simp[x]
   ·refine(Polynomial.natDegree_mul_le).trans ?_
    have h1:(X:L[X]).natDegree=1:=Polynomial.natDegree_X
    have h2:(D^2).natDegree<=2*D.natDegree:=Polynomial.natDegree_pow_le
    omega
 have b:(g*Polynomial.expand L 2 g).Splits:=by
  have hs:=Polynomial.SplittingField.splits (E*Polynomial.expand K 2 E)
  have wd:(E*Polynomial.expand K 2 E).map (algebraMap K L)=g*Polynomial.expand L 2 g:=by
   simp[E,g,φ,Polynomial.map_mul,Polynomial.map_expand,Polynomial.map_map]
  rwa [wd] at hs
 have e:g.Splits:=b.of_dvd (mul_ne_zero d (by
  intro I;exact d (Polynomial.expand_injective (by norm_num:0<2) (by simpa using I)))) (dvd_mul_right _ _)
 have l:(Polynomial.expand L 2 g).Splits:=b.of_dvd (mul_ne_zero d (by
  intro I;exact d (Polynomial.expand_injective (by norm_num:0<2) (by simpa using I)))) (dvd_mul_left _ _)
 have T:∀ α∈g.roots,∃ r:L,r^2=α:=by
  intro α wf
  have N:X-C α∣g:=Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots wf)
  have O:X^2-C α∣Polynomial.expand L 2 g:=by
   rcases N with ⟨q,hq⟩
   refine⟨Polynomial.expand L 2 q, ?_⟩
   rw[hq,map_mul,map_sub,Polynomial.expand_X,Polynomial.expand_C]
  have we:(X^2-C α).Splits:=l.of_dvd (by
   intro I;exact d (Polynomial.expand_injective (by norm_num:0<2) (by simpa using I))) O
  have J:(X^2-C α:L[X]).degree≠0:=by
   have wh:(X^2-C α:L[X]).natDegree=2:=by
    rw[sub_eq_add_neg,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    ·exact Polynomial.natDegree_X_pow 2
    ·simp[Polynomial.natDegree_X_pow]
   intro I;have:=Polynomial.natDegree_eq_of_degree_eq_some (n:=0) I;omega
  obtain⟨r,hr⟩:=we.exists_eval_eq_zero J
  refine⟨r, ?_⟩
  simp only[Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
   sub_eq_zero] at hr
  exact hr
 have P:∀ (M:Multiset L),(∀ α∈M,∃ r:L,r^2=α) ->
   Polynomial.resultant f (Polynomial.expand L 2 (M.map fun α=>X-C α).prod) o (2*M.card) =
    Polynomial.resultant H (M.map fun α=>X-C α).prod o M.card:=by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro _;simp
  | cons α M ih =>
    intro hM
    obtain⟨r,hr⟩:=hM α (Multiset.mem_cons_self _ _)
    have wa:∀ β∈M,∃ r':L,r'^2=β:=fun β wg=>hM β (Multiset.mem_cons_of_mem wg)
    set Q:L[X]:=(M.map fun β=>X-C β).prod
    have U:Q.Monic:=Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _=>Polynomial.monic_X_sub_C _)
    have h:Q.natDegree=M.card:=by
     dsimp[Q];rw[Polynomial.natDegree_multiset_prod_of_monic _ (fun p hp=>by
      rcases Multiset.mem_map.mp hp with ⟨a,_,rfl⟩;exact Polynomial.monic_X_sub_C a)]
     simp[Polynomial.natDegree_X_sub_C]
    have k:(Polynomial.expand L 2 Q).natDegree=2*M.card:=by
     rw[hBK,h]
    have c:(X-C α:L[X]).natDegree=1:=Polynomial.natDegree_X_sub_C α
    have j:(Polynomial.expand L 2 (X-C α)).natDegree=2:=by
     rw[hBK,c]
    rw[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,map_mul]
    have A:2*(M.card+1)=(Polynomial.expand L 2 (X-C α)).natDegree+(Polynomial.expand L 2 Q).natDegree:=by
     rw[j,k];omega
    have z:M.card+1=(X-C α:L[X]).natDegree+Q.natDegree:=by
     rw[c,h];omega
    rw[A,Polynomial.resultant_mul_right f _ _ o t,j,k,
     z,Polynomial.resultant_mul_right H _ _ o s,c,h,ih wa]
    congr 1
    rw[<- hr,lNF r,
     Polynomial.resultant_X_sub_C_pow_right f r o 2 t,
     Polynomial.resultant_X_sub_C_right H o (r^2) s]
    dsimp[f,H]
    simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
     Polynomial.expand_eval,mHh,mul_pow,CharTwo.neg_eq,one_pow,one_mul]
 set S:=g.roots
 have u:g=C g.leadingCoeff*(S.map fun α=>X-C α).prod:=e.eq_prod_roots
 have w:S.card=v:=by rw[<- B];exact e.natDegree_eq_card_roots.symm
 rw[<- w]
 conv_lhs=>rw[u,map_mul,Polynomial.expand_C]
 conv_rhs=>rw[u]
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right,P S T]
theorem mkB {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (b G:R[X]) (d a:ℕ)
  (f:b.natDegree<=d) (m:G.natDegree=a) :
  Polynomial.resultant (Polynomial.expand R 2 b) (Polynomial.expand R 2 G) (2*d) (2*a) =
   (Polynomial.resultant b G d a)^2:=by
 by_cases h:d=0
 ·subst h
  have g:b=C (b.coeff 0):=Polynomial.eq_C_of_natDegree_le_zero f
  rw[g,Polynomial.expand_C,mul_zero,
   Polynomial.resultant_C_left (Polynomial.expand R 2 G) 0 (2*a) (b.coeff 0),
   Polynomial.resultant_C_left G 0 a (b.coeff 0)]
  simp[pow_mul']
 ·have l:=fvt b 0 G (2*d) a (by omega) (by simp;omega) m
  have k:Polynomial.expand R 2 (0:R[X])=0:=map_zero _
  have j:(0:R[X])^2=0:=zero_pow (by norm_num)
  rw[k,j,mul_zero,add_zero,add_zero] at l
  rw[l]
  obtain⟨c,hc⟩:=Nat.exists_eq_add_of_le f
  have e:2*d=(b.natDegree+b.natDegree)+2*c:=by omega
  rw[sq,e,Polynomial.resultant_add_left_deg (b*b) G (b.natDegree+b.natDegree) a (2*c)
    Polynomial.natDegree_mul_le,
   Polynomial.resultant_mul_left b b G a (le_of_eq m),
   hc,Polynomial.resultant_add_left_deg b G b.natDegree a c le_rfl]
  ring
end ResultantExpand2
section KerDLocalDecomp
variable {F:Type*} [Field F] [CharP F 2]
private lemma hNJ:(2:Polynomial F)=0:=by
 rw[show (2:Polynomial F)=C (2:F) by
  rw[show (2:Polynomial F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one],
  CharTwo.two_eq_zero,map_zero]
private lemma jmB:(2:BiPoly F)=0:=by
 rw[show (2:BiPoly F)=C (2:Polynomial F) by
  rw[show (2:BiPoly F)=1+1 by ring,show (2:Polynomial F)=1+1 by ring,map_add,map_one],
  hNJ,map_zero]
private lemma edw (a b:Polynomial F):(a+b)^2=a^2+b^2:=by
 calc
  (a+b)^2=a^2+2*a*b+b^2:=by ring
  _=a^2+b^2:=by rw[hNJ];ring
private lemma dyw (a b:BiPoly F):(a+b)^2=a^2+b^2:=by
 calc
  (a+b)^2=a^2+2*a*b+b^2:=by ring
  _=a^2+b^2:=by rw[jmB];ring
private lemma fvQ (c:F) (n:ℕ) :
  ((C c+X:Polynomial F)^2)^n =
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c^2)^(n-l))*X^(2*l):=by
 have a:(C c+X:Polynomial F)^2=C (c^2)+X^2:=by
  rw[edw,<- map_pow]
 rw[a,add_comm,add_pow]
 apply Finset.sum_congr rfl;intro l _
 rw[<- pow_mul,<- map_pow,mul_assoc,
  show C ((c^2)^(n-l))*(Nat.choose n l:Polynomial F) =
   C ((Nat.choose n l:F)*(c^2)^(n-l)) by simp[mul_comm],mul_comm]
private lemma hDl (c:F) (n:ℕ) :
  ((C (C c)+X:BiPoly F)^2)^n =
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c^2)^(n-l)))*X^(2*l):=by
 have a:(C (C c)+X:BiPoly F)^2=C (C (c^2))+X^2:=by
  rw[dyw,<- map_pow,<- map_pow]
 rw[a,add_comm,add_pow]
 apply Finset.sum_congr rfl;intro l _
 rw[<- pow_mul,<- map_pow,<- map_pow,mul_assoc,
  show C (C ((c^2)^(n-l)))*(Nat.choose n l:BiPoly F) =
   C (C ((Nat.choose n l:F)*(c^2)^(n-l))) by simp[mul_comm],mul_comm]
private noncomputable def bzk (B A:ℕ) (c:ℕ->ℕ->F):BiPoly F :=
 ∑ b∈Finset.range (B+1),
  C (∑ a∈Finset.range (A+1),C (c a b)*X^(2*a))*X^b
private lemma uqB (B A:ℕ) (e:ℕ->ℕ->F) (j i:ℕ) :
  ((bzk B A e).coeff j).coeff i =
   if j<=B/\i % 2=0/\i/2<=A then e (i/2) j else 0:=by
 unfold bzk
 rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 by_cases k:j<=B
 ·rw[Finset.sum_eq_single j]
  ·rw[if_pos rfl,udi]
   simp_rw[coeff_C_mul_X_pow]
   by_cases h:i % 2=0/\i/2<=A
   ·rw[Finset.sum_eq_single (i/2)]
    ·rw[if_pos (by omega),if_pos ⟨k,h⟩]
    ·intro a _ d;rw[if_neg (by omega)]
    ·intro c;exact absurd (Finset.mem_range.mpr (by omega)) c
   ·rw[if_neg (by tauto)]
    apply Finset.sum_eq_zero;intro a f
    have:=Finset.mem_range.mp f
    rw[if_neg (by omega)]
  ·intro b _ d;rw[if_neg d.symm,coeff_zero]
  ·intro c;exact absurd (Finset.mem_range.mpr (by omega)) c
 ·rw[if_neg (by tauto)]
  apply Finset.sum_eq_zero;intro b g
  have:=Finset.mem_range.mp g
  rw[if_neg (by omega),coeff_zero]
private lemma u3z (P:BiPoly F) (j:ℕ) :
  (Polynomial.expand (Polynomial F) 2 P).coeff j =
   if j % 2=0 then P.coeff (j/2) else 0:=by
 rw[Polynomial.coeff_expand (by norm_num:0<2)]
 by_cases h:2∣j
 ·have a:j % 2=0:=Nat.mod_eq_zero_of_dvd h
  rw[if_pos h,if_pos a]
 ·have a:¬ j % 2=0:=fun b=>h (Nat.dvd_of_mod_eq_zero b)
  rw[if_neg h,if_neg a]
theorem hUp (l m:BiPoly F) (g h M:ℕ)
  (o:upY 2 g l) (p:upY 2 h m)
  (r:M<=2*g) (s:M<=2*h+2) :
  upY 2 M (l^2+X*m^2):=by
 intro j
 rw[coeff_add]
 have d:∀ (P:BiPoly F) (n:ℕ),(P^2).coeff n =
   if n % 2=0 then (P.coeff (n/2))^2 else 0:=by
  intro P n
  induction P using Polynomial.induction_on' generalizing n with
  | add a b ha hb =>
    rw[dyw,coeff_add,ha,hb,coeff_add]
    split_ifs
    ·rw[edw]
    ·simp
  | monomial k c =>
    simp only[monomial_pow,coeff_monomial]
    by_cases e:n % 2=0
    ·by_cases f:k=n/2
     ·subst f;simp[e,show n/2*2=n by omega]
     ·simp[e,f,show k*2≠n by omega]
    ·simp[e,show k*2≠n by omega]
 apply dvd_add
 ·rw[d]
  split_ifs with t
  ·have e:=o (j/2)
   have f:X^(2*(g-2*(j/2)))∣(l.coeff (j/2))^2:=by
    rw[pow_mul'];exact pow_dvd_pow_of_dvd e 2
   exact(pow_dvd_pow X (by omega:M-2*j<=2*(g-2*(j/2)))).trans f
  ·exact dvd_zero _
 ·cases j with
  | zero=>rw[coeff_X_mul_zero];exact dvd_zero _
  | succ j' =>
    rw[coeff_X_mul,d]
    split_ifs with q
    ·have e:=p (j'/2)
     have f:X^(2*(h-2*(j'/2)))∣(m.coeff (j'/2))^2:=by
      rw[pow_mul'];exact pow_dvd_pow_of_dvd e 2
     exact(pow_dvd_pow X (by omega:M-2*(j'+1)<=2*(h-2*(j'/2)))).trans f
    ·exact dvd_zero _
private lemma fAA (c:F) (n i:ℕ) :
  (((C c+X:Polynomial F)^2)^n).coeff i =
   if i % 2=0 then (Nat.choose n (i/2):F)*(c^2)^(n-i/2) else 0:=by
 rw[fvQ,udi]
 have a:∀ l,(C ((Nat.choose n l:F)*(c^2)^(n-l))*X^(2*l)).coeff i =
   if i=2*l then (Nat.choose n l:F)*(c^2)^(n-l) else 0:=fun l=>coeff_C_mul_X_pow _ _ _
 simp_rw[a]
 by_cases e:i % 2=0
 ·rw[if_pos e]
  by_cases f:i/2<n+1
  ·rw[Finset.sum_eq_single (i/2)]
   ·rw[if_pos (by omega)]
   ·intro l _ g;rw[if_neg (by omega)]
   ·intro b;exact absurd (Finset.mem_range.mpr f) b
  ·rw[Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
   apply Finset.sum_eq_zero;intro l d;have:=Finset.mem_range.mp d;rw[if_neg (by omega)]
 ·rw[if_neg e];apply Finset.sum_eq_zero;intro l _;rw[if_neg (by omega)]
private lemma uxI (x0 y0 c:F) (b a:ℕ) (i j:ℕ) :
  ((tU x0 y0 (C (C c)*C (X^2)^b*(X^2)^a)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*(Nat.choose b (i/2):F)*(x0^2)^(b-i/2) *
     ((Nat.choose a (j/2):F)*(y0^2)^(a-j/2))
   else 0:=by
 rw[ukZ,ukZ,aLu,uoE,aLu,uoE,uoE,bcU]
 simp only[C_comp,pow_comp,X_comp,<- map_pow,<- map_mul]
 rw[show ((C (C y0)+X:BiPoly F)^2)^a=(((C y0+X:Polynomial F)^2)^a).map C by
   simp only[Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X],
  Polynomial.coeff_C_mul,Polynomial.coeff_map,Polynomial.coeff_mul_C,
  coeff_C_mul,fAA,fAA]
 split_ifs<;>simp only[mul_zero,zero_mul,mul_assoc]
 all_goals omega
private lemma fvK (x0 y0 c:F) (a b:ℕ) (i j:ℕ) :
  ((tU x0 y0 (C (C c)*X*C (X^2)^a*(X^2)^b)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*y0*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2) *
     ((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else if i % 2=0/\j % 2=1 then
    c*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2) *
     ((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else 0:=by
 have e:C (C c)*X*C (X^2)^a*(X^2)^b =
   X*(C (C c)*C (X^2)^a*(X^2)^b):=by ring
 rw[e,ukZ,bcU,add_mul,coeff_add,coeff_add,
  coeff_C_mul,coeff_C_mul]
 rw[uxI x0 y0 c a b i j]
 cases j with
 | zero =>
   rw[coeff_X_mul_zero]
   simp only[Nat.zero_mod,zero_ne_one,and_false, ↓reduceIte,coeff_zero,add_zero,Nat.zero_div,Nat.sub_zero]
   split_ifs<;>ring
 | succ j' =>
   rw[coeff_X_mul,uxI x0 y0 c a b i j']
   by_cases f:i % 2=0
   ·by_cases h:(j'+1) % 2=0
    ·have d:j' % 2=1:=by omega
     simp only[f,h,d,and_self,one_ne_zero,and_false, ↓reduceIte,add_zero];ring
    ·have g:(j'+1) % 2=1:=by omega
     have d:j' % 2=0:=by omega
     have k:j'/2=(j'+1)/2:=by omega
     simp only[f,h,g,d,one_ne_zero,true_and,and_self,and_false, ↓reduceIte,mul_zero,zero_add,k]
   ·simp only[f,false_and, ↓reduceIte,mul_zero,add_zero]
private lemma ehc (x0 y0 c:F) (a b:ℕ) (i j:ℕ) :
  ((tU x0 y0 (C (C c)*C X*C (X^2)^a*(X^2)^b)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*x0*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2) *
     ((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else if i % 2=1/\j % 2=0 then
    c*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2) *
     ((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else 0:=by
 have e:C (C c)*C X*C (X^2)^a*(X^2)^b =
   C X*(C (C c)*C (X^2)^a*(X^2)^b):=by ring
 rw[e,ukZ,aLu,X_comp,coeff_C_mul,add_mul,coeff_add,coeff_C_mul]
 rw[uxI x0 y0 c a b i j]
 cases i with
 | zero =>
   rw[coeff_X_mul_zero]
   simp only[Nat.zero_mod,zero_ne_one,false_and, ↓reduceIte,add_zero,Nat.zero_div,Nat.sub_zero]
   split_ifs<;>ring
 | succ i' =>
   rw[coeff_X_mul,uxI x0 y0 c a b i' j]
   by_cases g:j % 2=0
   ·by_cases h:(i'+1) % 2=0
    ·have d:i' % 2=1:=by omega
     simp only[h,d,g,and_self,one_ne_zero,false_and, ↓reduceIte,add_zero];ring
    ·have f:(i'+1) % 2=1:=by omega
     have d:i' % 2=0:=by omega
     have k:i'/2=(i'+1)/2:=by omega
     simp only[h,f,d,g,one_ne_zero,and_true,and_self,false_and, ↓reduceIte,mul_zero,zero_add,k]
   ·simp only[g,and_false, ↓reduceIte,mul_zero,add_zero]
private lemma cLy {ι:Type*} (S:Finset ι) (x0 y0:F) (g:ι->BiPoly F) :
  tU x0 y0 (∑ e∈S,g e) = ∑ e∈S,tU x0 y0 (g e):=by
 classical
 induction S using Finset.induction_on with
 | empty=>unfold tU;simp
 | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
private lemma uqf (x0 y0:F):∀ (d g a f:ℕ) (c:F),
  (∑ b∈Finset.range (d+1), ∑ e∈Finset.range (g+1),
   (Nat.choose d b:F)*(x0^2)^(d-b) *
    ((Nat.choose g e:F)*(y0^2)^(g-e)) *
    (if a=b/\f=e then c else 0)) =
  c*((Nat.choose d a:F)*(x0^2)^(d-a) *
   ((Nat.choose g f:F)*(y0^2)^(g-f))):=by
 intro d g a f c
 by_cases o:a<=d<;>by_cases p:f<=g
 ·rw[Finset.sum_eq_single a,Finset.sum_eq_single f]
  ·simp;ring
  ·intro e _ l;simp[l.symm]
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
  ·intro b _ l;apply Finset.sum_eq_zero;intro e _;simp[l.symm]
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·rw[Nat.choose_eq_zero_of_lt (n:=g) (k:=f) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro b _;apply Finset.sum_eq_zero;intro e m
  have:=Finset.mem_range.mp m;simp[show f≠e by omega]
 ·rw[Nat.choose_eq_zero_of_lt (n:=d) (k:=a) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro b j;apply Finset.sum_eq_zero;intro e _
  have:=Finset.mem_range.mp j;simp[show a≠b by omega]
 ·rw[Nat.choose_eq_zero_of_lt (n:=d) (k:=a) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro b j;apply Finset.sum_eq_zero;intro e _
  have:=Finset.mem_range.mp j;simp[show a≠b by omega]
private lemma egF {b a:ℕ} (c:a<2) (h:b+a<=1):
 (b=0/\a=0)\/(b=1/\a=0)\/(b=0/\a=1):=by omega
private lemma u0f {b a:ℕ} (c:a<2) (h:b+a<=2):
 (b=0/\a=0)\/(b=1/\a=0)\/(b=2/\a=0)\/(b=0/\a=1)\/(b=1/\a=1):=by omega
private theorem cRB (c:F) (a b:ℕ) :
 C (C (C c))*((C (C (X:Polynomial F))^2)^a*(C (X:BiPoly F)^2)^b) =
 C (C (C c)*C ((X:Polynomial F)^2)^a*((X:BiPoly F)^2)^b):=by
 simp only [map_mul,map_pow];ring
private theorem erZ (c:F) (a b:ℕ) :
 C (C (C c))*((X:ContactPoly F)*(C (C (X:Polynomial F))^2)^a*(C (X:BiPoly F)^2)^b) =
 (X:ContactPoly F)*C (C (C c)*C ((X:Polynomial F)^2)^a*((X:BiPoly F)^2)^b):=by
 simp only [map_mul,map_pow];ring
private theorem iMj (c:F) (a b:ℕ) :
 C (C (C c))*((X:ContactPoly F)*(X:ContactPoly F)*(C (C (X:Polynomial F))^2)^a*(C (X:BiPoly F)^2)^b) =
 (X:ContactPoly F)*((X:ContactPoly F)*C (C (C c)*C ((X:Polynomial F)^2)^a*((X:BiPoly F)^2)^b)):=by
 simp only [map_mul,map_pow];ring
private theorem cRC (c:F) (a b:ℕ) :
 C (C (C c))*((C (X:BiPoly F)+C (C (X:Polynomial F))*(X:ContactPoly F))*(C (C (X:Polynomial F))^2)^a*(C (X:BiPoly F)^2)^b) =
 C (C (C c)*(X:BiPoly F)*C ((X:Polynomial F)^2)^a*((X:BiPoly F)^2)^b) +
 (X:ContactPoly F)*C (C (C c)*C (X:Polynomial F)*C ((X:Polynomial F)^2)^a*((X:BiPoly F)^2)^b):=by
 simp only [map_mul,map_pow,map_add];ring
private theorem fSY (c:F) (a b:ℕ) :
 C (C (C c))*((X:ContactPoly F)*(C (X:BiPoly F)+C (C (X:Polynomial F))*(X:ContactPoly F))*(C (C (X:Polynomial F))^2)^a*(C (X:BiPoly F)^2)^b) =
 (X:ContactPoly F)*C (C (C c)*(X:BiPoly F)*C ((X:Polynomial F)^2)^a*((X:BiPoly F)^2)^b) +
 (X:ContactPoly F)*((X:ContactPoly F)*C (C (C c)*C (X:Polynomial F)*C ((X:Polynomial F)^2)^a*((X:BiPoly F)^2)^b)):=by
 simp only [map_mul,map_pow,map_add];ring
private theorem fTa {wY W_F k s:ℕ} (o:0<wY) (x0 y0:F)
  (b:KerDIdx wY W_F s->F)
  (m:twOrdGE (∑ e:KerDIdx wY W_F s,locC (b e)*udF x0 y0 e.1) k) :
  ∀ c:IL k s,
   (∑ e:KerDIdx wY W_F s,b e*ugP k s x0 y0 e.1 c)=0:=by
 apply u4l k s
 have j:twOrdGE ((∑ e:KerDIdx wY W_F s,locC (b e)*udF x0 y0 e.1) -
   ∑ c:IL k s,locC (∑ e:KerDIdx wY W_F s,b e*ugP k s x0 y0 e.1 c) *
    SI c.1) k:=by
  have l:(∑ e:KerDIdx wY W_F s,locC (b e)*udF x0 y0 e.1) -
    ∑ c:IL k s,locC (∑ e:KerDIdx wY W_F s,b e*ugP k s x0 y0 e.1 c) *
     SI c.1 =
    ∑ e:KerDIdx wY W_F s,locC (b e) *
     (udF x0 y0 e.1 -
      ∑ c:IL k s,locC (ugP k s x0 y0 e.1 c)*SI c.1):=by
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro e _
   have n:∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z =>
    eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
   rw[n];refine congrArg₂ (· - ·) rfl ?_
   refine(Finset.sum_congr rfl fun c _ => ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[l]
  have d:∀ (S:Finset (KerDIdx wY W_F s)) (g:KerDIdx wY W_F s->LocalPoly F),
    (∀ e∈S,twOrdGE (g e) k)->twOrdGE (∑ e∈S,g e) k:=by
   intro S g p;classical
   induction S using Finset.induction_on with
   | empty=>simp[u3K]
   | insert a S ha ih =>
     rw[Finset.sum_insert ha]
     exact uwI (p a (Finset.mem_insert_self _ _)) (ih fun y q=>p y (Finset.mem_insert_of_mem q))
  apply d;intro e _
  have f:=(uew wY W_F s o e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I k s x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 f.1 f.2.1)
 have h:=uxQ m j
 rwa [sub_sub_cancel (G:=LocalPoly F)] at h
private theorem dwI {k s:ℕ} (q j e b:ℕ) (a:IL k s) (l:j<2) :
  ufB k s q j e b a=if a.1=(q,j,e,b) then 1 else 0:=by
 cases e with
 | zero=>rfl
 | succ a'' =>
   unfold ufB
   by_cases m:q+(a''+1)+b<k
   ·simp[show ¬ (q+(a''+1)+b>=k) by omega,l]
   ·rw[if_pos (by omega)]
    have f:a.1≠(q,j,a''+1,b):=by
     rcases a with ⟨⟨o,n,g,h⟩,d⟩
     intro c
     have p:=((ujg k s o n g h).mp d).2.1
     simp only[Prod.mk.injEq] at c
     rcases c with ⟨rfl,rfl,rfl,rfl⟩
     omega
    simp[f]
private theorem fAd (x0 y0:F) (g:BiPoly F) :
  (tU x0 y0 g).natDegree<=g.natDegree:=by
 unfold tU
 refine natDegree_comp_le.trans ?_
 have a:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=g.natDegree:=natDegree_map_le
 have b:(C (C y0)+X:BiPoly F).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
 nlinarith only[a,b]
private theorem iCv (Fpoly:ContactPoly F) (k W_F:ℕ) (x0 y0:F)
  (D B I:ℕ->ℕ->F)
  (a:∀ i j,((tU x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then D (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then I (i/2) (j/2) else 0)
  (g:∀ i j,((tU x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then B (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then I (i/2) (j/2) else 0)
  (y:∀ a' b',(Fpoly.coeff 0).natDegree/2<b'->D a' b'=0)
  (p:∀ a' b',(Fpoly.coeff 1).natDegree/2<b'->B a' b'=0)
  (o:∀ a' b',W_F/2<a'->D a' b'=0)
  (z:∀ a' b',W_F/2<a'->B a' b'=0)
  (l:∀ a' b',a'+b'<k->D a' b'=0)
  (m:∀ a' b',a'+b'<k->B a' b'=0) :
  ∃ Pe Po:BiPoly F,
   tU x0 y0 (Fpoly.coeff 0)*C X+tU x0 y0 (Fpoly.coeff 1)*X =
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po /\
   2*Pe.natDegree<=(Fpoly.coeff 0).natDegree /\
   2*Po.natDegree<=(Fpoly.coeff 1).natDegree /\
   upY 2 (2*k+1) Pe /\
   upY 2 (2*k) Po /\
   upY 2 (4*k+2) (Pe^2+X*Po^2):=by
 let Pe:BiPoly F:=C X*bzk ((Fpoly.coeff 0).natDegree/2) (W_F/2) D
 let Po:BiPoly F:=bzk ((Fpoly.coeff 1).natDegree/2) (W_F/2) B
 have u:tU x0 y0 (Fpoly.coeff 0)*C X+tU x0 y0 (Fpoly.coeff 1)*X =
   Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po:=by
  ext j i
  have v:(X*Polynomial.expand (Polynomial F) 2 Po).coeff j =
    if j=0 then 0 else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1):=by
   cases j with | zero=>rw[coeff_X_mul_zero];rfl | succ j'=>rw[coeff_X_mul];simp
  have t:(tU x0 y0 (Fpoly.coeff 1)*X).coeff j =
    if j=0 then 0 else (tU x0 y0 (Fpoly.coeff 1)).coeff (j-1):=by
   cases j with | zero=>rw[coeff_mul_X_zero];rfl | succ j'=>rw[coeff_mul_X];simp
  rw[coeff_add,coeff_mul_C,t,coeff_add,coeff_add,v,u3z]
  have E:((tU x0 y0 (Fpoly.coeff 0)).coeff j*X).coeff i +
    (if j=0 then (0:Polynomial F) else (tU x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff i =
    (if i=0 then 0 else ((tU x0 y0 (Fpoly.coeff 0)).coeff j).coeff (i-1)) +
    (if j=0 then 0 else ((tU x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff i):=by
   congr 1
   ·cases i with | zero=>rw[coeff_mul_X_zero];rfl | succ i'=>rw[coeff_mul_X];simp
   ·split_ifs<;>simp
  rw[E]
  cases j with
  | zero =>
    simp only[↓reduceIte,add_zero,Nat.zero_mod,Nat.zero_div,coeff_zero]
    dsimp[Pe];rw[coeff_C_mul]
    cases i with
    | zero=>rw[coeff_X_mul_zero];rfl
    | succ i' =>
      rw[coeff_X_mul]
      simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
      rw[a i' 0,uqB]
      simp only[Nat.zero_mod,and_true,zero_ne_one,and_false, ↓reduceIte,Nat.zero_div]
      by_cases b:i' % 2=0
      ·rw[if_pos b];by_cases f:i'/2<=W_F/2
       ·rw[if_pos ⟨Nat.zero_le _,b,f⟩]
       ·rw[if_neg fun h=>f h.2.2,o (i'/2) 0 (by clear*-f;omega)]
      ·rw[if_neg b,if_neg fun h=>b h.2.1]
  | succ j' =>
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
    rw[g i j']
    by_cases e:(j'+1) % 2=0
    ·rw[if_pos e,u3z,if_neg (by clear*-e;omega:¬ j' % 2=0),add_zero]
     dsimp[Pe];rw[coeff_C_mul]
     cases i with
     | zero =>
       rw[coeff_X_mul_zero]
       simp only[↓reduceIte,zero_add]
       rw[if_neg (by clear*-e;omega),if_neg (by clear*-e;omega)]
     | succ i' =>
       rw[coeff_X_mul]
       simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
       rw[a i' (j'+1),uqB]
       have s:j' % 2=1:=by clear*-e;omega
       have H:(if (i'+1) % 2=0/\j' % 2=0 then B ((i'+1)/2) (j'/2)
         else if (i'+1) % 2=1/\j' % 2=0 then I ((i'+1)/2) (j'/2) else 0)=0:=by
        split_ifs<;>first | rfl | omega
       rw[H,add_zero]
       by_cases b:i' % 2=0
       ·rw[if_pos ⟨b,e⟩]
        by_cases n:(j'+1)/2<=(Fpoly.coeff 0).natDegree/2
        ·by_cases x:i'/2<=W_F/2
         ·rw[if_pos ⟨n,b,x⟩]
         ·rw[if_neg fun h=>x h.2.2,o (i'/2) ((j'+1)/2) (by clear*-x;omega)]
        ·rw[if_neg fun h=>n h.1,y (i'/2) ((j'+1)/2) (by clear*-n;omega)]
       ·rw[if_neg fun h=>b h.1,if_neg fun h=>b h.1,if_neg fun h=>b h.2.1]
    ·have s:j' % 2=0:=by clear*-e;omega
     rw[if_neg e,u3z,if_pos s,zero_add]
     dsimp[Po];rw[uqB]
     cases i with
     | zero =>
       simp only[s, ↓reduceIte,zero_add,Nat.zero_mod,zero_ne_one,false_and,eq_self,true_and,Nat.zero_div,zero_le,and_true]
       by_cases n:j'/2<=(Fpoly.coeff 1).natDegree/2
       ·rw[if_pos n]
       ·rw[if_neg n,p 0 (j'/2) (by clear*-n;omega)]
     | succ i' =>
       simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
       rw[a i' (j'+1)]
       by_cases b:(i'+1) % 2=0
       ·have w:i' % 2=1:=by clear*-b;omega
        rw[if_neg (by clear*-w;omega),if_neg (by clear*-w;omega),zero_add,if_pos ⟨b,s⟩]
        by_cases n:j'/2<=(Fpoly.coeff 1).natDegree/2
        ·by_cases x:(i'+1)/2<=W_F/2
         ·rw[if_pos ⟨n,b,x⟩]
         ·rw[if_neg fun h=>x h.2.2,z ((i'+1)/2) (j'/2) (by clear*-x;omega)]
        ·rw[if_neg fun h=>n h.1,p ((i'+1)/2) (j'/2) (by clear*-n;omega)]
       ·have w:i' % 2=0:=by clear*-b;omega
        have G:i'/2=(i'+1)/2:=by clear*-b;omega
        have A:(j'+1)/2=j'/2:=by clear*-e;omega
        rw[if_neg (by clear*-e;omega),if_pos ⟨w,show (j'+1) % 2=1 by clear*-e;omega⟩,
         if_neg (by clear*-b;omega),if_pos ⟨show (i'+1) % 2=1 by clear*-b;omega,s⟩,
         if_neg fun h=>b h.2.1,G,A]
        exact CharTwo.add_self_eq_zero _
 have q:2*Pe.natDegree<=(Fpoly.coeff 0).natDegree:=by
  have f:Pe.natDegree<=(Fpoly.coeff 0).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j e
   ext i;dsimp[Pe];rw[coeff_C_mul]
   cases i with
   | zero=>rw[coeff_X_mul_zero]
   | succ i'=>rw[coeff_X_mul,uqB,if_neg (by clear*-e;omega)]
  clear*-f;omega
 have r:2*Po.natDegree<=(Fpoly.coeff 1).natDegree:=by
  have f:Po.natDegree<=(Fpoly.coeff 1).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j e
   ext i;dsimp[Po];rw[uqB];simp[show ¬ j<=(Fpoly.coeff 1).natDegree/2 by clear*-e;omega]
  clear*-f;omega
 have c:upY 2 (2*k+1) Pe:=by
  intro j;rw[X_pow_dvd_iff];intro i b
  dsimp[Pe];rw[coeff_C_mul]
  cases i with
  | zero=>rw[coeff_X_mul_zero]
  | succ i' =>
    rw[coeff_X_mul]
    simp only[uqB]
    split_ifs with h
    ·exact l (i'/2) j (by clear*-b h;omega)
    ·rfl
 have d:upY 2 (2*k) Po:=by
  intro j;rw[X_pow_dvd_iff];intro i b
  dsimp[Po];rw[uqB]
  split_ifs with h
  ·exact m (i/2) j (by clear*-b h;omega)
  ·rfl
 exact⟨Pe,Po,u,q,r,c,d,
  hUp Pe Po (2*k+1) (2*k) (4*k+2) c d (by omega) (by omega)⟩
theorem lZE {wY W_F k:ℕ} (x:0<wY) (x0 y0:F)
  (a:KerDIdx wY W_F 1->F)
  (K:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF x0 y0 e.1) k) :
  let Fpoly:ContactPoly F := ∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1
  ∃ Pe Po:BiPoly F,
   tU x0 y0 (Fpoly.coeff 0)*C X+tU x0 y0 (Fpoly.coeff 1)*X =
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po /\
   2*Pe.natDegree<=(Fpoly.coeff 0).natDegree /\
   2*Po.natDegree<=(Fpoly.coeff 1).natDegree /\
   upY 2 (2*k+1) Pe /\
   upY 2 (2*k) Po /\
   upY 2 (4*k+2) (Pe^2+X*Po^2):=by
 intro Fpoly
 let I (c d:ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=0/\e.1.2.1=0 then
    a e*(Nat.choose e.1.2.2.2 c:F)*(x0^2)^(e.1.2.2.2-c) *
     ((Nat.choose e.1.2.2.1 d:F)*(y0^2)^(e.1.2.2.1-d))
   else if e.1.1=0/\e.1.2.1=1 then
    a e*y0*(Nat.choose e.1.2.2.2 c:F)*(x0^2)^(e.1.2.2.2-c) *
     ((Nat.choose e.1.2.2.1 d:F)*(y0^2)^(e.1.2.2.1-d))
   else 0
 let J (c d:ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=1/\e.1.2.1=0 then
    a e*(Nat.choose e.1.2.2.2 c:F)*(x0^2)^(e.1.2.2.2-c) *
     ((Nat.choose e.1.2.2.1 d:F)*(y0^2)^(e.1.2.2.1-d))
   else if e.1.1=0/\e.1.2.1=1 then
    a e*x0*(Nat.choose e.1.2.2.2 c:F)*(x0^2)^(e.1.2.2.2-c) *
     ((Nat.choose e.1.2.2.1 d:F)*(y0^2)^(e.1.2.2.1-d))
   else 0
 let L (c d:ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=0/\e.1.2.1=1 then
    a e*(Nat.choose e.1.2.2.2 c:F)*(x0^2)^(e.1.2.2.2-c) *
     ((Nat.choose e.1.2.2.1 d:F)*(y0^2)^(e.1.2.2.1-d))
   else 0
 have B:=fTa x x0 y0 a K
 clear K
 have b:=@dwI k 1
 have y:∀ c d,c+d<k->I c d=0:=by
  intro c d W
  have E:(0,0,c,d)∈uvv k 1 :=
   (ujg k 1 0 0 c d).mpr ⟨by decide,by omega,Or.inl (by decide)⟩
  let g:IL k 1:=⟨(0,0,c,d),E⟩
  rw[<- B g];dsimp[I];apply Finset.sum_congr rfl;intro ⟨⟨G,H,n,l⟩,t⟩ _
  have A:=(uew wY W_F 1 x G H n l).mp t
  unfold ugP;dsimp only
  rcases egF A.1 A.2.1 with
   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·simp only[true_and, ↓reduceIte,b 0 0 _ _ g (by decide),g,Prod.mk.injEq]
   have f:=uqf x0 y0 l n c d (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at f ⊢
   rw[f];ring
  ·simp[b 0 1 _ _ g (by decide),g]
  ·simp only[true_and,zero_ne_one,one_ne_zero,and_false,false_and, ↓reduceIte,
    b 0 0 _ _ g (by decide),b 0 1 _ _ g (by decide),b 1 0 _ _ g (by decide),
    g,Prod.mk.injEq,Nat.cast_zero,mul_zero,add_zero]
   have f:=uqf x0 y0 l n c d y0
   have h:∀ u v:ℕ,y0*(if c=u/\d=v then (1:F) else 0) =
     if c=u/\d=v then y0 else 0:=fun u v=>by split_ifs<;>simp
   simp only[Nat.cast_ite,Nat.cast_one,Nat.cast_zero,h]
   rw[f];ring
 have z:∀ c d,c+d<k->J c d=0:=by
  intro c d W
  have E:(0,1,c,d)∈uvv k 1 :=
   (ujg k 1 0 1 c d).mpr ⟨by decide,by omega,Or.inl (by decide)⟩
  let g:IL k 1:=⟨(0,1,c,d),E⟩
  rw[<- B g];dsimp[J];apply Finset.sum_congr rfl;intro ⟨⟨G,H,n,l⟩,t⟩ _
  have A:=(uew wY W_F 1 x G H n l).mp t
  unfold ugP;dsimp only
  rcases egF A.1 A.2.1 with
   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·simp[b 0 0 _ _ g (by decide),g]
  ·simp only[true_and, ↓reduceIte,b 0 1 _ _ g (by decide),g,Prod.mk.injEq]
   have f:=uqf x0 y0 l n c d (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at f ⊢
   rw[f];ring
  ·simp only[true_and,zero_ne_one,one_ne_zero,false_and,and_false, ↓reduceIte,
    b 0 0 _ _ g (by decide),b 0 1 _ _ g (by decide),b 1 0 _ _ g (by decide),
    g,Prod.mk.injEq,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have f:=uqf x0 y0 l n c d x0
   have h:∀ u v:ℕ,x0*(if c=u/\d=v then (1:F) else 0) =
     if c=u/\d=v then x0 else 0:=fun u v=>by split_ifs<;>simp
   simp only[Nat.cast_ite,Nat.cast_one,Nat.cast_zero,h]
   rw[f];ring
 have o:∀ i j,((tU x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then I (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then L (i/2) (j/2)
   else 0:=by
  intro i j
  have T:Fpoly.coeff 0 = ∑ e:KerDIdx wY W_F 1,
    if e.1.1=0/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (a e))*X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
    else 0:=by
   dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨G,H,n,l⟩,t⟩ _
   have A:=(uew wY W_F 1 x G H n l).mp t
   rcases egF A.1 A.2.1 with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·simp only[true_and, ↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     cRB (a ⟨(0,0,n,l),t⟩) l n,coeff_C,if_pos rfl]
   ·simp only[one_ne_zero,false_and, ↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:ContactPoly F),p*(X*q*r)=X*(p*q*r) by intro p q r;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
   ·simp only[one_ne_zero,and_false, ↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     cRC (a ⟨(0,1,n,l),t⟩) l n,coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  rw[T,cLy,udi,udi]
  have S:(if i % 2=0/\j % 2=0 then I (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then L (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=0/\e.1.2.1=0 then
      (if i % 2=0/\j % 2=0 then a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2)) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then a e*y0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else if i % 2=0/\j % 2=1 then a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2)) else 0)
     else 0:=by
   dsimp[I,L];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[S];apply Finset.sum_congr rfl;intro e _
  by_cases w:e.1.1=0/\e.1.2.1=0
  ·simp only[w, ↓reduceIte]
   exact uxI x0 y0 (a e) e.1.2.2.2 e.1.2.2.1 i j
  ·by_cases D:e.1.1=0/\e.1.2.1=1
   ·simp only[w,D, ↓reduceIte]
    exact fvK x0 y0 (a e) e.1.2.2.2 e.1.2.2.1 i j
   ·simp only[w,D, ↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 have s:∀ i j,((tU x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then J (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then L (i/2) (j/2)
   else 0:=by
  intro i j
  have U:Fpoly.coeff 1 = ∑ e:KerDIdx wY W_F 1,
    if e.1.1=1/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (a e))*C X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
    else 0:=by
   dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨G,H,n,l⟩,t⟩ _
   have A:=(uew wY W_F 1 x G H n l).mp t
   rcases egF A.1 A.2.1 with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·simp only[zero_ne_one,one_ne_zero,false_and,and_false, ↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     cRB (a ⟨(0,0,n,l),t⟩) l n,coeff_C,if_neg one_ne_zero]
   ·simp only[true_and, ↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     erZ (a ⟨(1,0,n,l),t⟩) l n,coeff_X_mul,coeff_C,if_pos rfl]
   ·simp only[zero_ne_one,false_and, ↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     cRC (a ⟨(0,1,n,l),t⟩) l n,coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  rw[U,cLy,udi,udi]
  have S:(if i % 2=0/\j % 2=0 then J (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then L (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=1/\e.1.2.1=0 then
      (if i % 2=0/\j % 2=0 then a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2)) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then a e*x0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else if i % 2=1/\j % 2=0 then a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2)) else 0)
     else 0:=by
   dsimp[J,L];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[S];apply Finset.sum_congr rfl;intro e _
  by_cases w:e.1.1=1/\e.1.2.1=0
  ·simp only[w, ↓reduceIte]
   exact uxI x0 y0 (a e) e.1.2.2.2 e.1.2.2.1 i j
  ·by_cases D:e.1.1=0/\e.1.2.1=1
   ·simp only[w,D, ↓reduceIte]
    exact ehc x0 y0 (a e) e.1.2.2.2 e.1.2.2.1 i j
   ·simp only[w,D, ↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 clear B b
 have m:=fAd x0 y0
 have N:∀ c d,(Fpoly.coeff 0).natDegree/2<d->I c d=0:=by
  intro c d hb
  have R:=o (2*c) (2*d)
  have V:=m (Fpoly.coeff 0)
  have hz:(tU x0 y0 (Fpoly.coeff 0)).coeff (2*d)=0 :=
   Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at R;simpa using R.symm
 have P:∀ c d,(Fpoly.coeff 1).natDegree/2<d->J c d=0:=by
  intro c d hb
  have R:=s (2*c) (2*d)
  have V:=m (Fpoly.coeff 1)
  have hz:(tU x0 y0 (Fpoly.coeff 1)).coeff (2*d)=0 :=
   Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at R;simpa using R.symm
 have M:∀ c d,W_F/2<c->I c d=0:=by
  intro c d ha;dsimp[I];apply Finset.sum_eq_zero;intro ⟨⟨G,H,n,l⟩,t⟩ _
  have A:=(uew wY W_F 1 x G H n l).mp t
  have Q:l<c:=by omega
  split_ifs<;>simp[Nat.choose_eq_zero_of_lt Q]
 have O:∀ c d,W_F/2<c->J c d=0:=by
  intro c d ha;dsimp[J];apply Finset.sum_eq_zero;intro ⟨⟨G,H,n,l⟩,t⟩ _
  have A:=(uew wY W_F 1 x G H n l).mp t
  have Q:l<c:=by omega
  split_ifs<;>simp[Nat.choose_eq_zero_of_lt Q]
 exact iCv Fpoly k W_F x0 y0 I J L o s N P M O y z
private theorem lus (Fpoly:ContactPoly F) (k W_F:ℕ) (x0 y0:F):∀ (s H t N O:ℕ->ℕ->F),
   (∀ i j,((tU x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
    if i % 2=0/\j % 2=0 then s (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then N (i/2) (j/2) else 0) ->
   (∀ i j,((tU x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
    if i % 2=0/\j % 2=0 then H (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then N (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then O (i/2) (j/2) else 0) ->
   (∀ i j,((tU x0 y0 (Fpoly.coeff 2)).coeff j).coeff i =
    if i % 2=0/\j % 2=0 then t (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then O (i/2) (j/2) else 0) ->
   (∀ a' b',(Fpoly.coeff 0).natDegree/2<b'->s a' b'=0) ->
   (∀ a' b',(Fpoly.coeff 1).natDegree/2<b'->H a' b'=0) ->
   (∀ a' b',(Fpoly.coeff 2).natDegree/2<b'->t a' b'=0) ->
   (∀ a' b',W_F/2<a'->s a' b'=0/\H a' b'=0/\t a' b'=0) ->
   (∀ a0,a0<k->s a0 0=0) ->
   (∀ b0,b0<k->t 0 b0=0) ->
   (∀ a0 b0,a0+b0+1<k->s a0 (b0+1)+t (a0+1) b0=0) ->
   (∀ a0 b0,a0+b0<k->H a0 b0=0) ->
   ∃ Pe Po:BiPoly F,
    tU x0 y0 (Fpoly.coeff 0)*C (X^2) +
     tU x0 y0 (Fpoly.coeff 1)*(C X*X) +
     tU x0 y0 (Fpoly.coeff 2)*X^2 =
     Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po /\
    2*Pe.natDegree<=max (Fpoly.coeff 0).natDegree ((Fpoly.coeff 2).natDegree+2) /\
    2*Po.natDegree<=(Fpoly.coeff 1).natDegree /\
    upY 2 (2*k+2) Pe /\
    upY 2 (2*k+1) Po /\
    upY 2 (4*k+4) (Pe^2+X*Po^2):=by
  intro s H t N O a b c v I w n l m g q
  let Pe:BiPoly F :=
   C (X^2)*bzk ((Fpoly.coeff 0).natDegree/2) (W_F/2) s +
   X*bzk ((Fpoly.coeff 2).natDegree/2) (W_F/2) t
  let Po:BiPoly F :=
   C X*bzk ((Fpoly.coeff 1).natDegree/2) (W_F/2) H
  have D:tU x0 y0 (Fpoly.coeff 0)*C (X^2) +
    tU x0 y0 (Fpoly.coeff 1)*(C X*X) +
    tU x0 y0 (Fpoly.coeff 2)*X^2 =
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po:=by
   ext j i
   have Q:(((tU x0 y0 (Fpoly.coeff 0)*C (X^2)).coeff j).coeff i) =
     if 2<=i then ((tU x0 y0 (Fpoly.coeff 0)).coeff j).coeff (i-2) else 0:=by
    rw[coeff_mul_C,mul_comm,coeff_X_pow_mul']
   have R:(((tU x0 y0 (Fpoly.coeff 1)*(C X*X)).coeff j).coeff i) =
     if 1<=i/\1<=j then ((tU x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff (i-1) else 0:=by
    rw[<- mul_assoc]
    cases j with
    | zero=>rw[coeff_mul_X_zero,coeff_zero];simp
    | succ j' =>
      rw[coeff_mul_X,coeff_mul_C]
      cases i with
      | zero=>rw[coeff_mul_X_zero];simp
      | succ i'=>rw[coeff_mul_X];simp
   have S:(((tU x0 y0 (Fpoly.coeff 2)*X^2).coeff j).coeff i) =
     if 2<=j then ((tU x0 y0 (Fpoly.coeff 2)).coeff (j-2)).coeff i else 0:=by
    rw[mul_comm,coeff_X_pow_mul'];split_ifs<;>simp
   have E:(X*Polynomial.expand (Polynomial F) 2 Po).coeff j =
     if j=0 then 0 else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1):=by
    cases j with | zero=>rw[coeff_X_mul_zero];rfl | succ j'=>rw[coeff_X_mul];simp
   rw[coeff_add,coeff_add,coeff_add,coeff_add,Q,R,S,coeff_add,coeff_add,
    E,u3z]
   have x:∀ u f,(Pe.coeff u).coeff f =
     (if f % 2=0/\2<=f then s (f/2-1) u else 0) +
     (if f % 2=0/\1<=u then t (f/2) (u-1) else 0):=by
    intro u f;dsimp[Pe]
    simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
    apply congrArg₂ (· + ·)
    ·split_ifs with h1 h2
     ·rw[uqB]
      have L:(f-2)/2=f/2-1:=by omega
      rw[L]
      by_cases B:f/2-1<=W_F/2
      ·by_cases r:u<=(Fpoly.coeff 0).natDegree/2
       ·rw[if_pos ⟨r,by omega,B⟩]
       ·rw[if_neg fun h=>r h.1,v _ _ (by clear*-r;omega)]
      ·rw[if_neg fun h=>B h.2.2,(n _ _ (by clear*-B;omega)).1]
     ·rw[uqB,if_neg (by omega)]
     ·omega
     ·rfl
    ·cases u with
     | zero=>rw[coeff_X_mul_zero,coeff_zero];simp
     | succ j0' =>
       rw[coeff_X_mul]
       simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,le_add_iff_nonneg_left,zero_le,and_true,
        uqB]
       by_cases e:f % 2=0
       ·rw[if_pos e]
        by_cases B:f/2<=W_F/2
        ·by_cases r:j0'<=(Fpoly.coeff 2).natDegree/2
         ·rw[if_pos ⟨r,e,B⟩]
         ·rw[if_neg fun h=>r h.1,w _ _ (by clear*-r;omega)]
        ·rw[if_neg fun h=>B h.2.2,(n _ _ (by clear*-B;omega)).2.2]
       ·rw[if_neg e,if_neg fun h=>e h.2.1]
   have z:∀ u f,(Po.coeff u).coeff f =
     if f % 2=1 then H (f/2) u else 0:=by
    intro u f;dsimp[Po];rw[coeff_C_mul]
    cases f with
    | zero=>rw[coeff_X_mul_zero];simp
    | succ i0' =>
      rw[coeff_X_mul]
      simp only[uqB]
      by_cases e:(i0'+1) % 2=1
      ·rw[if_pos e]
       have hd:i0'/2=(i0'+1)/2:=by omega
       rw[hd]
       by_cases B:(i0'+1)/2<=W_F/2
       ·by_cases r:u<=(Fpoly.coeff 1).natDegree/2
        ·rw[if_pos ⟨r,by omega,B⟩]
        ·rw[if_neg fun h=>r h.1,I _ _ (by clear*-r;omega)]
       ·rw[if_neg fun h=>B h.2.2,(n _ _ (by clear*-B;omega)).2.1]
      ·rw[if_neg e,if_neg (by omega)]
   rcases(show (i % 2=0/\j % 2=0)\/(i % 2=1/\j % 2=0) \/
     (i % 2=0/\j % 2=1)\/(i % 2=1/\j % 2=1) by omega) with
    ⟨K,J⟩ | ⟨K,J⟩ | ⟨K,J⟩ | ⟨K,J⟩
   ·
    rw[if_pos J]
    have d:(if j=0 then (0:Polynomial F) else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1)).coeff i=0:=by
     cases j with
     | zero=>simp
     | succ j'=>simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel];rw[u3z,if_neg (by omega),coeff_zero]
    rw[d,add_zero,x (j/2) i]
    have M:(if 1<=i/\1<=j then ((tU x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff (i-1) else 0)=0:=by
     split_ifs with h1
     ·rw[b];split_ifs<;>first | rfl | omega
     ·rfl
    rw[M,add_zero]
    apply congrArg₂ (· + ·)
    ·split_ifs with h1 h2
     ·rw[a,if_pos (by omega)];congr 1<;>omega
     ·omega
     ·omega
     ·rfl
    ·split_ifs with h1 h2
     ·rw[c,if_pos (by omega)];congr 1<;>omega
     ·omega
     ·omega
     ·rfl
   ·
    rw[if_pos J]
    have d:(if j=0 then (0:Polynomial F) else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1)).coeff i=0:=by
     cases j with
     | zero=>simp
     | succ j'=>simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel];rw[u3z,if_neg (by omega),coeff_zero]
    rw[d,add_zero,x (j/2) i]
    simp only[show ¬ i % 2=0 by omega,false_and, ↓reduceIte,add_zero]
    have h1:(if 2<=i then ((tU x0 y0 (Fpoly.coeff 0)).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h; · rw[a];split_ifs<;>first | rfl | omega
     ·rfl
    rw[h1,zero_add]
    by_cases W:2<=j
    ·rw[if_pos ⟨by omega,by omega⟩,if_pos W,b,c]
     rw[if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
     rw[show (i-1)/2=i/2 by omega,show (j-1)/2=(j-2)/2 by omega]
     exact CharTwo.add_self_eq_zero _
    ·have U:j=0:=by omega
     subst U;simp
   ·
    rw[if_neg (by omega:¬ j % 2=0),coeff_zero,zero_add]
    have V:1<=j:=by omega
    cases j with
    | zero=>omega
    | succ j' =>
      simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,u3z,
       show j' % 2=0 by omega,z,show ¬ i % 2=1 by omega]
      have P:(if 2<=j'+1 then ((tU x0 y0 (Fpoly.coeff 2)).coeff (j'+1-2)).coeff i else 0)=0:=by
       split_ifs with h; · rw[c];split_ifs<;>first | rfl | omega
       ·rfl
      rw[P,add_zero]
      by_cases G:2<=i
      ·rw[if_pos G,if_pos ⟨by omega,V⟩,a,b]
       rw[if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
       rw[show (i-2)/2=(i-1)/2 by omega,show (j'+1)/2=j'/2 by omega]
       exact CharTwo.add_self_eq_zero _
      ·have e:i=0:=by omega
       subst e;simp
   ·
    rw[if_neg (by omega:¬ j % 2=0),coeff_zero,zero_add]
    cases j with
    | zero=>omega
    | succ j' =>
      simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,u3z,
       show j' % 2=0 by omega,z,K]
      have h1:(if 2<=i then ((tU x0 y0 (Fpoly.coeff 0)).coeff (j'+1)).coeff (i-2) else 0)=0:=by
       split_ifs with h; · rw[a];split_ifs<;>first | rfl | omega
       ·rfl
      have P:(if 2<=j'+1 then ((tU x0 y0 (Fpoly.coeff 2)).coeff (j'+1-2)).coeff i else 0)=0:=by
       split_ifs with h; · rw[c];split_ifs<;>first | rfl | omega
       ·rfl
      rw[h1,P,zero_add,add_zero,if_pos ⟨by omega,by omega⟩,b,if_pos (by omega)]
      rw[show (i-1)/2=i/2 by omega]
  have y:2*Pe.natDegree<=max (Fpoly.coeff 0).natDegree ((Fpoly.coeff 2).natDegree+2):=by
   have wa:Pe.natDegree<=max ((Fpoly.coeff 0).natDegree/2) ((Fpoly.coeff 2).natDegree/2+1):=by
    rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j J
    ext i;dsimp[Pe];simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
    have h1:(if 2<=i then ((bzk ((Fpoly.coeff 0).natDegree/2) (W_F/2) s).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h; · rw[uqB,if_neg (by omega)]
     ·rfl
    have h2:((X*bzk ((Fpoly.coeff 2).natDegree/2) (W_F/2) t).coeff j).coeff i=0:=by
     cases j with | zero=>rw[coeff_X_mul_zero,coeff_zero] | succ j'=>rw[coeff_X_mul,uqB,if_neg (by omega)]
    rw[h1,h2,add_zero]
   omega
  have A:2*Po.natDegree<=(Fpoly.coeff 1).natDegree:=by
   have wa:Po.natDegree<=(Fpoly.coeff 1).natDegree/2:=by
    rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j J
    ext i;dsimp[Po];rw[coeff_C_mul]
    cases i with | zero=>rw[coeff_X_mul_zero] | succ i'=>rw[coeff_X_mul,uqB,if_neg (by omega)]
   omega
  have o:upY 2 (2*k+2) Pe:=by
   intro j;rw[X_pow_dvd_iff];intro i K
   dsimp[Pe];simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
   by_cases T:i % 2=0
   ·by_cases G:2<=i
    ·cases j with
     | zero =>
       rw[coeff_X_mul_zero]
       simp only[G, ↓reduceIte,coeff_zero,add_zero,uqB]
       split_ifs with h
       ·exact l ((i-2)/2) (by omega)
       ·rfl
     | succ j' =>
       rw[coeff_X_mul]
       simp only[G, ↓reduceIte,uqB]
       have h1:(if j'+1<=(Fpoly.coeff 0).natDegree/2/\(i-2) % 2=0/\(i-2)/2<=W_F/2 then
         s ((i-2)/2) (j'+1) else 0)=s (i/2-1) (j'+1):=by
        rw[show (i-2)/2=i/2-1 by omega]
        split_ifs with h
        ·rfl
        ·symm;by_cases r:j'+1<=(Fpoly.coeff 0).natDegree/2
         ·exact(n _ _ (by omega)).1
         ·exact v _ _ (by omega)
       have h2:(if j'<=(Fpoly.coeff 2).natDegree/2/\i % 2=0/\i/2<=W_F/2 then
         t (i/2) j' else 0)=t (i/2) j':=by
        split_ifs with h
        ·rfl
        ·symm;by_cases r:j'<=(Fpoly.coeff 2).natDegree/2
         ·exact(n _ _ (by omega)).2.2
         ·exact w _ _ (by omega)
       rw[h1,h2,show i/2=(i/2-1)+1 by omega]
       exact g (i/2-1) j' (by omega)
    ·have e:i=0:=by omega
     subst e
     rw[if_neg (by omega),zero_add]
     cases j with
     | zero=>rw[coeff_X_mul_zero,coeff_zero]
     | succ j' =>
       rw[coeff_X_mul]
       simp only[uqB]
       split_ifs with h
       ·exact m j' (by omega)
       ·rfl
   ·have h1:(if 2<=i then ((bzk ((Fpoly.coeff 0).natDegree/2) (W_F/2) s).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h; · rw[uqB,if_neg (by omega)]
     ·rfl
    have h2:((X*bzk ((Fpoly.coeff 2).natDegree/2) (W_F/2) t).coeff j).coeff i=0:=by
     cases j with | zero=>rw[coeff_X_mul_zero,coeff_zero] | succ j'=>rw[coeff_X_mul,uqB,if_neg (by omega)]
    rw[h1,h2,add_zero]
  have p:upY 2 (2*k+1) Po:=by
   intro j;rw[X_pow_dvd_iff];intro i K
   dsimp[Po];rw[coeff_C_mul]
   cases i with
   | zero=>rw[coeff_X_mul_zero]
   | succ i' =>
     rw[coeff_X_mul]
     simp only[uqB]
     split_ifs with h
     ·exact q (i'/2) j (by omega)
     ·rfl
  exact⟨Pe,Po,D,y,A,o,p,
   hUp Pe Po (2*k+2) (2*k+1) (4*k+4) o p (by omega) (by omega)⟩
private def aCI {wY W_F:ℕ} (x0 y0:F) (a:KerDIdx wY W_F 2->F)
  (e:KerDIdx wY W_F 2) (b c:ℕ):F :=
 a e*(Nat.choose e.1.2.2.2 b:F)*(x0^2)^(e.1.2.2.2-b) *
  ((Nat.choose e.1.2.2.1 c:F)*(y0^2)^(e.1.2.2.1-c))
private def cid {wY W_F:ℕ} (x0 y0:F) (a:KerDIdx wY W_F 2->F) (b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 2,
  if e.1.1=0/\e.1.2.1=0 then aCI x0 y0 a e b c
  else if e.1.1=0/\e.1.2.1=1 then y0*aCI x0 y0 a e b c else 0
private def cB5 {wY W_F:ℕ} (x0 y0:F) (a:KerDIdx wY W_F 2->F) (b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 2,
  if e.1.1=1/\e.1.2.1=0 then aCI x0 y0 a e b c
  else if e.1.1=0/\e.1.2.1=1 then x0*aCI x0 y0 a e b c
  else if e.1.1=1/\e.1.2.1=1 then y0*aCI x0 y0 a e b c else 0
private def b5f {wY W_F:ℕ} (x0 y0:F) (a:KerDIdx wY W_F 2->F) (b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 2,
  if e.1.1=2/\e.1.2.1=0 then aCI x0 y0 a e b c
  else if e.1.1=1/\e.1.2.1=1 then x0*aCI x0 y0 a e b c else 0
private def b5g {wY W_F:ℕ} (x0 y0:F) (a:KerDIdx wY W_F 2->F) (b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 2,
  if e.1.1=0/\e.1.2.1=1 then aCI x0 y0 a e b c else 0
private def b5h {wY W_F:ℕ} (x0 y0:F) (a:KerDIdx wY W_F 2->F) (b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 2,
  if e.1.1=1/\e.1.2.1=1 then aCI x0 y0 a e b c else 0
private lemma iqD {k:ℕ} (d b:ℕ) (a:IL k 2) :
  ufB k 2 0 2 d b a =
   match d with
   | 0=>if a.1=(0,2,0,b) then 1 else 0
   | a''+1 =>
     if a''+1+b<k then
      (if a.1=(0,0,a'',b+1) then 1 else 0) +
      (if a.1=(2,0,a'',b) then 1 else 0)
     else 0:=by
 cases d with
 | zero=>rfl
 | succ a'' =>
   unfold ufB;dsimp only
   by_cases c:a''+1+b<k
   ·rw[if_neg (by omega),if_neg (by omega),@dwI k 2 0 0 a'' (b+1) a (by decide),
     @dwI k 2 2 0 a'' b a (by decide),if_pos c]
   ·rw[if_pos (by omega),if_neg c]
private lemma imX {wY W_F:ℕ} (h:0<wY) (x0 y0:F) (a:KerDIdx wY W_F 2->F) :
  ∀ i j,((tU x0 y0 ((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then cid x0 y0 a (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then b5g x0 y0 a (i/2) (j/2) else 0:=by
 have l:(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0 = ∑ e:KerDIdx wY W_F 2,
   if e.1.1=0/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=0/\e.1.2.1=1 then C (C (a e))*X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else 0:=by
  rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨n,o,f,d⟩,k⟩ _
  have g:=(uew wY W_F 2 h n o f d).mp k
  rcases u0f g.1 g.2.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,pow_zero,one_mul,one_mul,cRB (a ⟨(0,0,f,d),k⟩) d f,coeff_C,if_pos rfl]
  ·simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_one,pow_zero,mul_one,show ∀ (p q r:ContactPoly F),p*(X*q*r)=X*(p*q*r) by intro p q r;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
  ·simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,mul_one,sq,show ∀ (p q r:ContactPoly F),p*(X*X*q*r)=X*(p*X*q*r) by intro p q r;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
  ·simp only[zero_ne_one,one_ne_zero,and_false,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,pow_one,one_mul,cRC (a ⟨(0,1,f,d),k⟩) d f,coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  ·simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_one,pow_one,show ∀ (p q r s:ContactPoly F),p*(X*q*r*s)=X*(p*q*r*s) by intro p q r s;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
 intro i j;rw[l,cLy,udi,udi]
 have m:(if i % 2=0/\j % 2=0 then cid x0 y0 a (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then b5g x0 y0 a (i/2) (j/2) else 0) =
   ∑ e:KerDIdx wY W_F 2,
    if e.1.1=0/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then aCI x0 y0 a e (i/2) (j/2) else 0)
    else if e.1.1=0/\e.1.2.1=1 then
     (if i % 2=0/\j % 2=0 then y0*aCI x0 y0 a e (i/2) (j/2)
      else if i % 2=0/\j % 2=1 then aCI x0 y0 a e (i/2) (j/2) else 0)
    else 0:=by
  dsimp only[cid,b5g];split_ifs<;>first
   | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
   | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
 rw[m];apply Finset.sum_congr rfl;intro e _
 have g:=(uew wY W_F 2 h e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 rcases u0f g.1 g.2.1 with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩
 ·simp only[b,c,true_and,↓reduceIte];exact uxI x0 y0 (a e) e.1.2.2.2 e.1.2.2.1 i j
 ·simp only[b,c,one_ne_zero,zero_ne_one,false_and,and_false,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 ·simp only[b,c,show (2:ℕ)≠0 by decide,false_and,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 ·simp only[b,c,one_ne_zero,zero_ne_one,and_false,true_and,↓reduceIte]
  rw[fvK];dsimp only[aCI];split_ifs<;>ring
 ·simp only[b,c,one_ne_zero,false_and,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
private lemma imY {wY W_F:ℕ} (k:0<wY) (x0 y0:F) (a:KerDIdx wY W_F 2->F) :
  ∀ i j,((tU x0 y0 ((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then cB5 x0 y0 a (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then b5g x0 y0 a (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then b5h x0 y0 a (i/2) (j/2) else 0:=by
 have l:(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1 = ∑ e:KerDIdx wY W_F 2,
   if e.1.1=1/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=0/\e.1.2.1=1 then C (C (a e))*C X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=1/\e.1.2.1=1 then C (C (a e))*X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else 0:=by
  rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨n,o,c,b⟩,g⟩ _
  have h:=(uew wY W_F 2 k n o c b).mp g
  rcases u0f h.1 h.2.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,pow_zero,one_mul,one_mul,cRB (a ⟨(0,0,c,b),g⟩) b c,coeff_C,if_neg one_ne_zero]
  ·simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_one,pow_zero,mul_one,erZ (a ⟨(1,0,c,b),g⟩) b c,coeff_X_mul,coeff_C,if_pos rfl]
  ·simp only[show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,mul_one,sq,show ∀ (p q r:ContactPoly F),p*(X*X*q*r)=X*(X*(p*q*r)) by intro p q r;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul,coeff_X_mul_zero]
  ·simp only[zero_ne_one,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,pow_one,one_mul,cRC (a ⟨(0,1,c,b),g⟩) b c,coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  ·simp only[one_ne_zero,and_false,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_one,pow_one,fSY (a ⟨(1,1,c,b),g⟩) b c,coeff_add,coeff_X_mul,coeff_C,if_pos rfl,coeff_X_mul,coeff_X_mul_zero,add_zero]
 intro i j;rw[l,cLy,udi,udi]
 have m:(if i % 2=0/\j % 2=0 then cB5 x0 y0 a (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then b5g x0 y0 a (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then b5h x0 y0 a (i/2) (j/2) else 0) =
   ∑ e:KerDIdx wY W_F 2,
    if e.1.1=1/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then aCI x0 y0 a e (i/2) (j/2) else 0)
    else if e.1.1=0/\e.1.2.1=1 then
     (if i % 2=0/\j % 2=0 then x0*aCI x0 y0 a e (i/2) (j/2)
      else if i % 2=1/\j % 2=0 then aCI x0 y0 a e (i/2) (j/2) else 0)
    else if e.1.1=1/\e.1.2.1=1 then
     (if i % 2=0/\j % 2=0 then y0*aCI x0 y0 a e (i/2) (j/2)
      else if i % 2=0/\j % 2=1 then aCI x0 y0 a e (i/2) (j/2) else 0)
    else 0:=by
  dsimp only[cB5,b5g,b5h];split_ifs<;>first
   | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
   | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
 rw[m];apply Finset.sum_congr rfl;intro e _
 have h:=(uew wY W_F 2 k e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 rcases u0f h.1 h.2.1 with ⟨d,f⟩|⟨d,f⟩|⟨d,f⟩|⟨d,f⟩|⟨d,f⟩
 ·simp only[d,f,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 ·simp only[d,f,true_and,↓reduceIte];exact uxI x0 y0 (a e) e.1.2.2.2 e.1.2.2.1 i j
 ·simp only[d,f,show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 ·simp only[d,f,zero_ne_one,one_ne_zero,false_and,true_and,↓reduceIte]
  rw[ehc];dsimp only[aCI];split_ifs<;>ring
 ·simp only[d,f,one_ne_zero,zero_ne_one,and_false,false_and,true_and,↓reduceIte]
  rw[fvK];dsimp only[aCI];split_ifs<;>ring
private lemma imZ {wY W_F:ℕ} (k:0<wY) (x0 y0:F) (a:KerDIdx wY W_F 2->F) :
  ∀ i j,((tU x0 y0 ((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then b5f x0 y0 a (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then b5h x0 y0 a (i/2) (j/2) else 0:=by
 have l:(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2 = ∑ e:KerDIdx wY W_F 2,
   if e.1.1=2/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=1/\e.1.2.1=1 then C (C (a e))*C X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else 0:=by
  rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨n,o,c,b⟩,g⟩ _
  have h:=(uew wY W_F 2 k n o c b).mp g
  rcases u0f h.1 h.2.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,pow_zero,one_mul,one_mul,cRB (a ⟨(0,0,c,b),g⟩) b c,coeff_C,if_neg (by decide)]
  ·simp only[show (1:ℕ)≠2 by decide,zero_ne_one,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_one,pow_zero,mul_one,erZ (a ⟨(1,0,c,b),g⟩) b c,coeff_X_mul,coeff_C,if_neg one_ne_zero]
  ·simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,mul_one,sq,iMj (a ⟨(2,0,c,b),g⟩) b c,coeff_X_mul,coeff_X_mul,coeff_C,if_pos rfl]
  ·simp only[show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_zero,pow_one,one_mul,cRC (a ⟨(0,1,c,b),g⟩) b c,coeff_add,coeff_C,if_neg (by decide),zero_add,coeff_X_mul,coeff_C,if_neg one_ne_zero]
  ·simp only[show (1:ℕ)≠2 by decide,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
   rw[pow_one,pow_one,fSY (a ⟨(1,1,c,b),g⟩) b c,coeff_add,coeff_X_mul,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_X_mul,coeff_C,if_pos rfl]
 intro i j;rw[l,cLy,udi,udi]
 have m:(if i % 2=0/\j % 2=0 then b5f x0 y0 a (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then b5h x0 y0 a (i/2) (j/2) else 0) =
   ∑ e:KerDIdx wY W_F 2,
    if e.1.1=2/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then aCI x0 y0 a e (i/2) (j/2) else 0)
    else if e.1.1=1/\e.1.2.1=1 then
     (if i % 2=0/\j % 2=0 then x0*aCI x0 y0 a e (i/2) (j/2)
      else if i % 2=1/\j % 2=0 then aCI x0 y0 a e (i/2) (j/2) else 0)
    else 0:=by
  dsimp only[b5f,b5h];split_ifs<;>first
   | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
   | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
 rw[m];apply Finset.sum_congr rfl;intro e _
 have h:=(uew wY W_F 2 k e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 rcases u0f h.1 h.2.1 with ⟨d,f⟩|⟨d,f⟩|⟨d,f⟩|⟨d,f⟩|⟨d,f⟩
 ·simp only[d,f,show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 ·simp only[d,f,show (1:ℕ)≠2 by decide,zero_ne_one,false_and,and_false,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 ·simp only[d,f,true_and,↓reduceIte];exact uxI x0 y0 (a e) e.1.2.2.2 e.1.2.2.1 i j
 ·simp only[d,f,show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];simp only [tU,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 ·simp only[d,f,show (1:ℕ)≠2 by decide,false_and,true_and,↓reduceIte]
  rw[ehc];dsimp only[aCI];split_ifs<;>ring
theorem ega {wY W_F k:ℕ} (A:0<wY) (x0 y0:F)
  (l:KerDIdx wY W_F 2->F)
  (T:twOrdGE (∑ e:KerDIdx wY W_F 2,locC (l e)*udF x0 y0 e.1) k) :
  let Fpoly:ContactPoly F := ∑ e:KerDIdx wY W_F 2,cC (l e)*ucS e.1
  ave x0 y0 (Fpoly.coeff 0) (2*k-2) /\
  ave x0 y0 (Fpoly.coeff 1) (2*k-1) /\
  ave x0 y0 (Fpoly.coeff 2) (2*k-2) /\
  ∃ Pe Po:BiPoly F,
   tU x0 y0 (Fpoly.coeff 0)*C (X^2) +
    tU x0 y0 (Fpoly.coeff 1)*(C X*X) +
    tU x0 y0 (Fpoly.coeff 2)*X^2 =
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po /\
   2*Pe.natDegree<=max (Fpoly.coeff 0).natDegree ((Fpoly.coeff 2).natDegree+2) /\
   2*Po.natDegree<=(Fpoly.coeff 1).natDegree /\
   upY 2 (2*k+2) Pe /\
   upY 2 (2*k+1) Po /\
   upY 2 (4*k+4) (Pe^2+X*Po^2):=by
 intro Fpoly
 let m:=aCI x0 y0 l
 let Q:=cid x0 y0 l
 let A1:=cB5 x0 y0 l
 let P:=b5f x0 y0 l
 let C0:=b5g x0 y0 l
 let C1:=b5h x0 y0 l
 have z:=fTa A x0 y0 l T
 clear T
 have a:=@dwI k 2
 have d:=@iqD k
 have D:∀ g h,g+h<k->A1 g h=0:=by
  intro g h K
  let b:IL k 2:=⟨(0,1,g,h),
   (ujg k 2 0 1 g h).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- z b];dsimp[A1,cB5,m,aCI];apply Finset.sum_congr rfl;intro ⟨⟨L,M,v,r⟩,J⟩ _
  have B:=(uew wY W_F 2 A L M v r).mp J
  unfold ugP;dsimp only
  rcases u0f B.1 B.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[zero_ne_one,false_and, ↓reduceIte,a 0 0 _ _ b (by decide),b,
    Prod.mk.injEq,one_ne_zero,and_false,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  ·simp only[true_and, ↓reduceIte,a 0 1 _ _ b (by decide),b,Prod.mk.injEq]
   have q:=uqf x0 y0 r v g h (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at q ⊢
   rw[q];ring
  ·simp only[show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and, ↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro c _;apply Finset.sum_eq_zero;intro f _
   rw[d];cases c<;>simp[b]
  ·simp only[zero_ne_one,false_and,true_and, ↓reduceIte,
    a 0 0 _ _ b (by decide),a 0 1 _ _ b (by decide),a 1 0 _ _ b (by decide),
    b,Prod.mk.injEq,one_ne_zero,Nat.cast_zero,mul_zero,zero_add,add_zero,Nat.cast_ite,Nat.cast_one]
   have q:=uqf x0 y0 r v g h x0
   have n:∀ c f,x0*(if g=c/\h=f then (1:F) else 0) =
     if g=c/\h=f then x0 else 0:=fun c f=>by split_ifs<;>ring
   simp_rw[n];rw[q];ring
  ·simp only[one_ne_zero,and_false,false_and,true_and, ↓reduceIte]
   have N:∀ c f,ufB k 2 0 2 c f b=0:=fun c f=>by
    rw[d];cases c<;>simp[b]
   simp_rw[a 0 1 _ _ b (by decide),N,a 1 1 _ _ b (by decide)]
   simp only[b,Prod.mk.injEq,true_and,zero_ne_one,false_and, ↓reduceIte,
    Nat.cast_zero,mul_zero,add_zero,Nat.cast_ite,Nat.cast_one]
   have q:=uqf x0 y0 r v g h y0
   have n:∀ c f,y0*(if g=c/\h=f then (1:F) else 0) =
     if g=c/\h=f then y0 else 0:=fun c f=>by split_ifs<;>ring
   simp_rw[n];rw[q];ring
 have E:∀ g h,g+h+1<k->C0 g h=0:=by
  intro g h K
  let b:IL k 2:=⟨(1,0,g,h),
   (ujg k 2 1 0 g h).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- z b];dsimp[C0,b5g,m,aCI];apply Finset.sum_congr rfl;intro ⟨⟨L,M,v,r⟩,J⟩ _
  have B:=(uew wY W_F 2 A L M v r).mp J
  unfold ugP;dsimp only
  rcases u0f B.1 B.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp[a 0 0 _ _ b (by decide),b]
  ·simp[a 0 1 _ _ b (by decide),b]
  ·simp only[show (2:ℕ)≠0 by decide,false_and, ↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro c _;apply Finset.sum_eq_zero;intro f _
   rw[d];cases c<;>simp[b]
  ·simp only[true_and, ↓reduceIte,
    a 0 0 _ _ b (by decide),a 0 1 _ _ b (by decide),a 1 0 _ _ b (by decide),
    b,Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,zero_add,Nat.cast_ite,Nat.cast_one]
   have q:=uqf x0 y0 r v g h (1:F)
   simp only[one_mul] at q;rw[q];ring
  ·simp only[one_ne_zero,false_and, ↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro c _;apply Finset.sum_eq_zero;intro f _
   have N:ufB k 2 0 2 c f b=0:=by rw[d];cases c<;>simp[b]
   rw[a 0 1 _ _ b (by decide),N,a 1 1 _ _ b (by decide)];simp[b]
 have G:∀ g h,g+h+1<k->C1 g h=0:=by
  intro g h K
  let b:IL k 2:=⟨(1,1,g,h),
   (ujg k 2 1 1 g h).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- z b];dsimp[C1,b5h,m,aCI];apply Finset.sum_congr rfl;intro ⟨⟨L,M,v,r⟩,J⟩ _
  have B:=(uew wY W_F 2 A L M v r).mp J
  unfold ugP;dsimp only
  rcases u0f B.1 B.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp[a 0 0 _ _ b (by decide),b]
  ·simp[a 0 1 _ _ b (by decide),b]
  ·simp only[show (2:ℕ)≠1 by decide,false_and, ↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro c _;apply Finset.sum_eq_zero;intro f _
   rw[d];cases c<;>simp[b]
  ·simp[a 0 0 _ _ b (by decide),a 0 1 _ _ b (by decide),a 1 0 _ _ b (by decide),b]
  ·simp only[true_and, ↓reduceIte]
   have N:∀ c f,ufB k 2 0 2 c f b=0:=fun c f=>by
    rw[d];cases c<;>simp[b]
   simp_rw[a 0 1 _ _ b (by decide),N,a 1 1 _ _ b (by decide)]
   simp only[b,Prod.mk.injEq,one_ne_zero,false_and,true_and, ↓reduceIte,
    Nat.cast_zero,mul_zero,zero_add,Nat.cast_ite,Nat.cast_one]
   have q:=uqf x0 y0 r v g h (1:F)
   simp only[one_mul] at q;rw[q];ring
 have y:∀ h,h<k->P 0 h=0:=by
  intro h K
  let b:IL k 2:=⟨(0,2,0,h),
   (ujg k 2 0 2 0 h).mpr ⟨by decide,by omega,Or.inr rfl⟩⟩
  rw[<- z b];dsimp[P,b5f,m,aCI];apply Finset.sum_congr rfl;intro ⟨⟨L,M,v,r⟩,J⟩ _
  have B:=(uew wY W_F 2 A L M v r).mp J
  unfold ugP;dsimp only
  rcases u0f B.1 B.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp[a 0 0 _ _ b (by decide),b]
  ·simp[a 0 1 _ _ b (by decide),b]
  ·simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide, ↓reduceIte]
   have H:∀ c f,((ufB k 2 0 2 c f b:ℕ):F) =
     if 0=c/\h=f then 1 else 0:=fun c f=>by
    rw[d];cases c with
    | zero=>simp[b]
    | succ a'' =>
      simp only[b,Prod.mk.injEq,show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,
       Nat.zero_ne_add_one,false_and,and_false, ↓reduceIte,Nat.cast_zero]
      split_ifs<;>simp
   simp_rw[H];have q:=uqf x0 y0 r v 0 h (1:F)
   simp only[one_mul] at q;rw[q];simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
  ·simp[a 0 0 _ _ b (by decide),a 0 1 _ _ b (by decide),a 1 0 _ _ b (by decide),b]
  ·simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide, ↓reduceIte]
   have H:∀ c f,((ufB k 2 0 2 c f b:ℕ):F) =
     if 0=c/\h=f then 1 else 0:=fun c f=>by
    rw[d];cases c with
    | zero=>simp[b]
    | succ a'' =>
      simp only[b,Prod.mk.injEq,show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,
       Nat.zero_ne_add_one,false_and,and_false, ↓reduceIte,Nat.cast_zero]
      split_ifs<;>simp
   simp_rw[a 0 1 _ _ b (by decide),H,a 1 1 _ _ b (by decide)]
   simp only[b,Prod.mk.injEq,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,false_and,and_false, ↓reduceIte,
    Nat.cast_zero,mul_zero,zero_add,add_zero]
   have n:∀ c f,x0*(if 0=c/\h=f then (1:F) else 0) =
     if 0=c/\h=f then x0 else 0:=fun c f=>by split_ifs<;>ring
   simp_rw[n];rw[uqf x0 y0 r v 0 h x0];simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
 have o:∀ g h,g+h+2<k->P (g+1) h=0:=by
  intro g h K
  let b:IL k 2:=⟨(2,0,g,h),
   (ujg k 2 2 0 g h).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- z b];dsimp[P,b5f,m,aCI];apply Finset.sum_congr rfl;intro ⟨⟨L,M,v,r⟩,J⟩ _
  have B:=(uew wY W_F 2 A L M v r).mp J
  unfold ugP;dsimp only
  rcases u0f B.1 B.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp[a 0 0 _ _ b (by decide),b]
  ·simp[a 0 1 _ _ b (by decide),b]
  ·simp only[true_and, ↓reduceIte]
   have H:∀ c f,((ufB k 2 0 2 c f b:ℕ):F) =
     if g+1=c/\h=f then 1 else 0:=fun c f=>by
    rw[d];cases c with
    | zero=>simp[b]
    | succ a'' =>
      simp only[b,Prod.mk.injEq,show (2:ℕ)≠0 by decide,false_and, ↓reduceIte,zero_add,
       Nat.add_right_cancel_iff]
      by_cases I:g=a''/\h=f
      ·rcases I with ⟨rfl,rfl⟩;simp only[show g+1+h<k by omega, ↓reduceIte,and_self,Nat.cast_one]
      ·simp only[I,and_false,false_and,true_and, ↓reduceIte,ite_self,Nat.cast_zero]
   simp_rw[H];have q:=uqf x0 y0 r v (g+1) h (1:F)
   simp only[one_mul] at q;rw[q];ring
  ·simp[a 0 0 _ _ b (by decide),a 0 1 _ _ b (by decide),a 1 0 _ _ b (by decide),b]
  ·simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide, ↓reduceIte]
   have H:∀ c f,((ufB k 2 0 2 c f b:ℕ):F) =
     if g+1=c/\h=f then 1 else 0:=fun c f=>by
    rw[d];cases c with
    | zero=>simp[b]
    | succ a'' =>
      simp only[b,Prod.mk.injEq,show (2:ℕ)≠0 by decide,false_and, ↓reduceIte,zero_add,
       Nat.add_right_cancel_iff]
      by_cases I:g=a''/\h=f
      ·rcases I with ⟨rfl,rfl⟩;simp only[show g+1+h<k by omega, ↓reduceIte,and_self,Nat.cast_one]
      ·simp only[I,and_false,false_and,true_and, ↓reduceIte,ite_self,Nat.cast_zero]
   simp_rw[a 0 1 _ _ b (by decide),H,a 1 1 _ _ b (by decide)]
   simp only[b,Prod.mk.injEq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,
    false_and,and_false, ↓reduceIte,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have n:∀ c f,x0*(if g+1=c/\h=f then (1:F) else 0) =
     if g+1=c/\h=f then x0 else 0:=fun c f=>by split_ifs<;>ring
   simp_rw[n];rw[uqf x0 y0 r v (g+1) h x0];ring
 have x:∀ g,g<k->Q g 0=0:=by
  intro g K
  let b:IL k 2:=⟨(0,0,g,0),
   (ujg k 2 0 0 g 0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- z b];dsimp[Q,cid,m,aCI];apply Finset.sum_congr rfl;intro ⟨⟨L,M,v,r⟩,J⟩ _
  have B:=(uew wY W_F 2 A L M v r).mp J
  unfold ugP;dsimp only
  rcases u0f B.1 B.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero, ↓reduceIte,
    a 0 0 _ _ b (by decide),b,Prod.mk.injEq,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   have q:=uqf x0 y0 r v g 0 (1:F);simp only[one_mul] at q;rw[q]
   simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
  ·simp[a 0 1 _ _ b (by decide),b]
  ·simp only[show (2:ℕ)≠0 by decide,false_and, ↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro c _;apply Finset.sum_eq_zero;intro f _
   rw[d];cases c with
   | zero=>simp[b]
   | succ a'' =>
     simp only[b,Prod.mk.injEq,show (0:ℕ)≠2 by decide,Nat.zero_ne_add_one,
      false_and,and_false, ↓reduceIte,Nat.cast_zero]
     split_ifs<;>simp
  ·simp only[true_and,zero_ne_one,one_ne_zero,and_false,false_and, ↓reduceIte,
    a 0 0 _ _ b (by decide),a 0 1 _ _ b (by decide),a 1 0 _ _ b (by decide),
    b,Prod.mk.injEq,Nat.cast_zero,mul_zero,add_zero,Nat.cast_ite,Nat.cast_one]
   have n:∀ c f,y0*(if g=c/\0=f then (1:F) else 0) =
     if g=c/\0=f then y0 else 0:=fun c f=>by split_ifs<;>ring
   simp_rw[n];rw[uqf x0 y0 r v g 0 y0]
   simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
  ·simp only[one_ne_zero,false_and, ↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro c _;apply Finset.sum_eq_zero;intro f _
   have H:ufB k 2 0 2 c f b=0:=by
    rw[d];cases c with
    | zero=>simp[b]
    | succ a'' =>
      simp only[b,Prod.mk.injEq,show (0:ℕ)≠2 by decide,Nat.zero_ne_add_one,
       false_and,and_false, ↓reduceIte]
      split_ifs<;>simp
   rw[a 0 1 _ _ b (by decide),H,a 1 1 _ _ b (by decide)];simp[b]
 have w:∀ g h,g+h+1<k->Q g (h+1)+P (g+1) h=0:=by
  intro g h K
  let b:IL k 2:=⟨(0,0,g,h+1),
   (ujg k 2 0 0 g (h+1)).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- z b];dsimp[Q,cid,P,b5f,m,aCI];rw[<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨⟨L,M,v,r⟩,J⟩ _
  have B:=(uew wY W_F 2 A L M v r).mp J
  unfold ugP;dsimp only
  have H:∀ c f,((ufB k 2 0 2 c f b:ℕ):F) =
    if g+1=c/\h=f then 1 else 0:=fun c f=>by
   rw[d];cases c with
   | zero=>simp[b]
   | succ a'' =>
     simp only[b,Prod.mk.injEq,show (0:ℕ)≠2 by decide,false_and, ↓reduceIte,add_zero,
      Nat.add_right_cancel_iff]
     by_cases I:g=a''/\h=f
     ·rcases I with ⟨rfl,rfl⟩;simp only[show g+1+h<k by omega, ↓reduceIte,and_self,Nat.cast_one]
     ·simp only[I,and_false,false_and,true_and, ↓reduceIte,ite_self,Nat.cast_zero]
  rcases u0f B.1 B.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[true_and,show (0:ℕ)≠2 by decide,zero_ne_one,one_ne_zero,false_and,and_false, ↓reduceIte,add_zero,
    a 0 0 _ _ b (by decide),b,Prod.mk.injEq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   have q:=uqf x0 y0 r v g (h+1) (1:F);simp only[one_mul] at q;rw[q];ring
  ·simp[a 0 1 _ _ b (by decide),b]
  ·simp only[show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,false_and,true_and, ↓reduceIte,zero_add]
   simp_rw[H];have q:=uqf x0 y0 r v (g+1) h (1:F)
   simp only[one_mul] at q;rw[q];ring
  ·simp only[true_and,show (0:ℕ)≠2 by decide,zero_ne_one,one_ne_zero,false_and,and_false, ↓reduceIte,add_zero,
    a 0 0 _ _ b (by decide),a 0 1 _ _ b (by decide),a 1 0 _ _ b (by decide),
    b,Prod.mk.injEq,Nat.cast_zero,mul_zero,Nat.cast_ite,Nat.cast_one]
   have n:∀ c f,y0*(if g=c/\h+1=f then (1:F) else 0) =
     if g=c/\h+1=f then y0 else 0:=fun c f=>by split_ifs<;>ring
   simp_rw[n];rw[uqf x0 y0 r v g (h+1) y0];ring
  ·simp only[one_ne_zero,zero_ne_one,show (1:ℕ)≠2 by decide,false_and,and_false,true_and, ↓reduceIte,zero_add]
   simp_rw[a 0 1 _ _ b (by decide),H,a 1 1 _ _ b (by decide)]
   simp only[b,Prod.mk.injEq,zero_ne_one,one_ne_zero,false_and,and_false, ↓reduceIte,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have n:∀ c f,x0*(if g+1=c/\h=f then (1:F) else 0) =
     if g+1=c/\h=f then x0 else 0:=fun c f=>by split_ifs<;>ring
   simp_rw[n];rw[uqf x0 y0 r v (g+1) h x0];ring
 have O:∀ g h,g+h+1<k->Q g h=0:=by
  intro g h K
  cases h with
  | zero=>exact x g (by omega)
  | succ b0' =>
    have S:=w g b0' (by omega)
    have wg:=o g b0' (by omega)
    rw[wg,add_zero] at S;exact S
 clear z a d
 have s:=imX A x0 y0 l
 have t:=imY A x0 y0 l
 have u:=imZ A x0 y0 l
 have wb:ave x0 y0 (Fpoly.coeff 0) (2*k-2):=by
  intro i j we;rw[s];split_ifs with q H
  ·exact O (i/2) (j/2) (by omega)
  ·exact E (i/2) (j/2) (by omega)
  ·rfl
 have wc:ave x0 y0 (Fpoly.coeff 1) (2*k-1):=by
  intro i j we;rw[t];split_ifs with q H h3
  ·exact D (i/2) (j/2) (by omega)
  ·exact E (i/2) (j/2) (by omega)
  ·exact G (i/2) (j/2) (by omega)
  ·rfl
 have wd:ave x0 y0 (Fpoly.coeff 2) (2*k-2):=by
  intro i j we;rw[u];split_ifs with q H
  ·cases ha:i/2 with
   | zero=>exact y (j/2) (by omega)
   | succ a''=>exact o a'' (j/2) (by omega)
  ·exact G (i/2) (j/2) (by omega)
  ·rfl
 have p:=fAd x0 y0
 have U:∀ c f,(Fpoly.coeff 0).natDegree/2<f->Q c f=0:=by
  intro c f hb;have N:=s (2*c) (2*f);have wf:=p (Fpoly.coeff 0)
  have hz:(tU x0 y0 (Fpoly.coeff 0)).coeff (2*f)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at N;simpa using N.symm
 have V:∀ c f,(Fpoly.coeff 1).natDegree/2<f->A1 c f=0:=by
  intro c f hb;have N:=t (2*c) (2*f);have wf:=p (Fpoly.coeff 1)
  have hz:(tU x0 y0 (Fpoly.coeff 1)).coeff (2*f)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at N;simpa using N.symm
 have W:∀ c f,(Fpoly.coeff 2).natDegree/2<f->P c f=0:=by
  intro c f hb;have N:=u (2*c) (2*f);have wf:=p (Fpoly.coeff 2)
  have hz:(tU x0 y0 (Fpoly.coeff 2)).coeff (2*f)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at N;simpa using N.symm
 have wa:∀ c f,W_F/2<c->Q c f=0/\A1 c f=0/\P c f=0:=by
  intro c f ha
  have R:∀ e:KerDIdx wY W_F 2,m e c f=0:=fun ⟨⟨L,M,v,r⟩,J⟩ => by
   have B:=(uew wY W_F 2 A L M v r).mp J
   have wh:r<c:=by omega
   dsimp[m,aCI];simp[Nat.choose_eq_zero_of_lt wh]
  dsimp[m] at R;dsimp[Q,cid,A1,cB5,P,b5f];exact⟨Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[R e],
   Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[R e],
   Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[R e]⟩
 obtain⟨Pe,Po,q,H,h3,h4,h5,h6⟩:=lus Fpoly k W_F x0 y0 Q A1 P C0 C1
  s t u U V W wa x y w D
 exact⟨wb,wc,wd,Pe,Po,q,H,h3,h4,h5,h6⟩
