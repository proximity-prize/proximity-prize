import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
import Mathlib.FieldTheory.SplittingField.Construction
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb ucn
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section ResultantExpand2
private lemma P8 {L:Type*} [Field L] [CharP L 2] (r:L):
  Polynomial.expand L 2 (X-C (r ^ 2))=(X-C r) ^ 2:=by
 have h2:(2:Polynomial L)=0:=by
  rw[show (2:Polynomial L)=C (2:L) by
   rw[show (2:Polynomial L)=1+1 by ring,show (2:L)=1+1 by ring,map_add,map_one],
   CharTwo.two_eq_zero,map_zero]
 rw[map_sub,Polynomial.expand_X,Polynomial.expand_C]
 calc
  X ^ 2-C (r ^ 2)=X ^ 2-2*X*C r+C (r ^ 2):=by
    rw[h2,zero_mul,zero_mul,sub_zero,CharTwo.sub_eq_add]
  _=(X-C r) ^ 2:=by rw[map_pow];ring
private lemma P9 {R:Type*} [CommRing R] [CharP R 2] (a b:R):
  (a+b) ^ 2=a ^ 2+b ^ 2:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 calc
  (a+b) ^ 2=a ^ 2+2*a*b+b ^ 2:=by ring
  _=a ^ 2+b ^ 2:=by rw[h2];ring
private lemma N6 {R:Type*} [CommRing R] (p:R[X]):
  (Polynomial.expand R 2 p).natDegree<=2*p.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 rw[Polynomial.coeff_expand (by norm_num:0<2)]
 split_ifs with hdiv
 .exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
 .rfl
private lemma N5 {R:Type*} [CommRing R] [IsDomain R] (p:R[X]):
  (Polynomial.expand R 2 p).natDegree=2*p.natDegree:=by
 by_cases hp:p=0
 .simp[hp]
 .rw[Polynomial.natDegree_expand,mul_comm]
theorem JrP {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (Pe Po G:R[X]) (df dg2:ℕ)
  (hPe:2*Pe.natDegree<=df) (MM:2*Po.natDegree+1<=df) (hG:G.natDegree=dg2):
  Polynomial.resultant (Polynomial.expand R 2 Pe+X*Polynomial.expand R 2 Po)
    (Polynomial.expand R 2 G) df (2*dg2)=
   Polynomial.resultant (Pe ^ 2+X*Po ^ 2) G df dg2:=by
 by_cases hG0:G=0
 .subst hG0;subst hG;simp
 let K:=FractionRing R
 have hRK:Function.Injective (algebraMap R K):=IsFractionRing.injective R K
 haveI:CharP K 2:=charP_of_injective_ringHom hRK 2
 let GK:K[X]:=G.map (algebraMap R K)
 let L:=(GK*Polynomial.expand K 2 GK).SplittingField
 have hKL:Function.Injective (algebraMap K L):=(algebraMap K L).injective
 haveI:CharP L 2:=charP_of_injective_ringHom hKL 2
 let φ:R→+*L:=(algebraMap K L).comp (algebraMap R K)
 have hφ:Function.Injective φ:=hKL.comp hRK
 apply hφ
 rw[<-Polynomial.resultant_map_map,<-Polynomial.resultant_map_map]
 rw[Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X,
  Polynomial.map_expand,Polynomial.map_expand,Polynomial.map_expand]
 set pe:L[X]:=Pe.map φ
 set po:L[X]:=Po.map φ
 set g:L[X]:=G.map φ
 have BML:g≠0:=(Polynomial.map_ne_zero_iff hφ).mpr hG0
 have EYT:g.natDegree=dg2:=by
  dsimp[g];rw[Polynomial.natDegree_map_eq_of_injective hφ,hG]
 have Mr:2*pe.natDegree<=df:=by
  dsimp[pe];rw[Polynomial.natDegree_map_eq_of_injective hφ];exact hPe
 have Py:2*po.natDegree+1<=df:=by
  dsimp[po];rw[Polynomial.natDegree_map_eq_of_injective hφ];exact MM
 set f:L[X]:=Polynomial.expand L 2 pe+X*Polynomial.expand L 2 po
 set H:L[X]:=pe ^ 2+X*po ^ 2
 have Mx:f.natDegree<=df:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  .exact (N6 pe).trans Mr
  .by_cases hpo0:po=0
   .simp[hpo0]
   .refine (Polynomial.natDegree_mul_le).trans ?_
    have h1:(X:L[X]).natDegree=1:=Polynomial.natDegree_X
    have h2:=N6 po
    omega
 have HZ5:H.natDegree<=df:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  .exact (Polynomial.natDegree_pow_le).trans Mr
  .by_cases hpo0:po=0
   .simp[hpo0]
   .refine (Polynomial.natDegree_mul_le).trans ?_
    have h1:(X:L[X]).natDegree=1:=Polynomial.natDegree_X
    have h2:(po ^ 2).natDegree<=2*po.natDegree:=Polynomial.natDegree_pow_le
    omega
 have MP:(g*Polynomial.expand L 2 g).Splits:=by
  have hs:=Polynomial.SplittingField.splits (GK*Polynomial.expand K 2 GK)
  have heq:(GK*Polynomial.expand K 2 GK).map (algebraMap K L)=g*Polynomial.expand L 2 g:=by
   simp[GK,g,φ,Polynomial.map_mul,Polynomial.map_expand,Polynomial.map_map]
  rwa [heq] at hs
 have MT:g.Splits:=MP.of_dvd (mul_ne_zero BML (by
  intro h0;exact BML (Polynomial.expand_injective (by norm_num:0<2) (by simpa using h0)))) (dvd_mul_right _ _)
 have N8:(Polynomial.expand L 2 g).Splits:=MP.of_dvd (mul_ne_zero BML (by
  intro h0;exact BML (Polynomial.expand_injective (by norm_num:0<2) (by simpa using h0)))) (dvd_mul_left _ _)
 have Iuj:∀ α∈g.roots,∃ r:L,r ^ 2=α:=by
  intro α hα
  have GcI:X-C α∣g:=Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hα)
  have Doe:X ^ 2-C α∣Polynomial.expand L 2 g:=by
   rcases GcI with ⟨q,hq⟩
   refine ⟨Polynomial.expand L 2 q,?_⟩
   rw[hq,map_mul,map_sub,Polynomial.expand_X,Polynomial.expand_C]
  have hsp:(X ^ 2-C α).Splits:=N8.of_dvd (by
   intro h0;exact BML (Polynomial.expand_injective (by norm_num:0<2) (by simpa using h0))) Doe
  have B1W:(X ^ 2-C α:L[X]).degree≠0:=by
   have hnd:(X ^ 2-C α:L[X]).natDegree=2:=by
    rw[sub_eq_add_neg,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    .exact Polynomial.natDegree_X_pow 2
    .simp[Polynomial.natDegree_X_pow]
   intro h0;have:=Polynomial.natDegree_eq_of_degree_eq_some (n:=0) h0;omega
  obtain ⟨r,hr⟩:=hsp.exists_eval_eq_zero B1W
  refine ⟨r,?_⟩
  simp only[Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
   sub_eq_zero] at hr
  exact hr
 have GcU:∀ (M:Multiset L),(∀ α∈M,∃ r:L,r ^ 2=α) ->
   Polynomial.resultant f (Polynomial.expand L 2 (M.map fun α=>X-C α).prod) df (2*M.card)=
    Polynomial.resultant H (M.map fun α=>X-C α).prod df M.card:=by
  intro M
  induction M using Multiset.induction_on with
  | empty=>
    intro _;simp
  | cons α M ih=>
    intro hM
    obtain ⟨r,hr⟩:=hM α (Multiset.mem_cons_self _ _)
    have hM':∀ β∈M,∃ r':L,r' ^ 2=β:=fun β hβ=>hM β (Multiset.mem_cons_of_mem hβ)
    set Q:L[X]:=(M.map fun β=>X-C β).prod
    have Pq:Q.Monic:=Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _=>Polynomial.monic_X_sub_C _)
    have Fou:Q.natDegree=M.card:=by
     dsimp[Q];rw[Polynomial.natDegree_multiset_prod_of_monic _ (fun p hp=>by
      rcases Multiset.mem_map.mp hp with ⟨a,_,rfl⟩;exact Polynomial.monic_X_sub_C a)]
     simp[Polynomial.natDegree_X_sub_C]
    have Mp:(Polynomial.expand L 2 Q).natDegree=2*M.card:=by
     rw[N5,Fou]
    have Lq:(X-C α:L[X]).natDegree=1:=Polynomial.natDegree_X_sub_C α
    have Mo:(Polynomial.expand L 2 (X-C α)).natDegree=2:=by
     rw[N5,Lq]
    rw[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,map_mul]
    have Nr:2*(M.card+1)=(Polynomial.expand L 2 (X-C α)).natDegree+(Polynomial.expand L 2 Q).natDegree:=by
     rw[Mo,Mp];omega
    have Nn:M.card+1=(X-C α:L[X]).natDegree+Q.natDegree:=by
     rw[Lq,Fou];omega
    rw[Nr,Polynomial.resultant_mul_right f _ _ df Mx,Mo,Mp,
     Nn,Polynomial.resultant_mul_right H _ _ df HZ5,Lq,Fou,ih hM']
    congr 1
    rw[<-hr,P8 r,
     Polynomial.resultant_X_sub_C_pow_right f r df 2 Mx,
     Polynomial.resultant_X_sub_C_right H df (r ^ 2) HZ5]
    dsimp[f,H]
    simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
     Polynomial.expand_eval,P9,mul_pow,CharTwo.neg_eq,one_pow,one_mul]
 set S:=g.roots
 have N0:g=C g.leadingCoeff*(S.map fun α=>X-C α).prod:=MT.eq_prod_roots
 have NL:S.card=dg2:=by rw[<-EYT];exact MT.natDegree_eq_card_roots.symm
 rw[<-NL]
 conv_lhs=>rw[N0,map_mul,Polynomial.expand_C]
 conv_rhs=>rw[N0]
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right,GcU S Iuj]
theorem Sji {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (Pe G:R[X]) (df2 dg2:ℕ)
  (hPe:Pe.natDegree<=df2) (hG:G.natDegree=dg2):
  Polynomial.resultant (Polynomial.expand R 2 Pe) (Polynomial.expand R 2 G) (2*df2) (2*dg2)=
   (Polynomial.resultant Pe G df2 dg2) ^ 2:=by
 by_cases hdf2:df2=0
 .subst hdf2
  have P5:Pe=C (Pe.coeff 0):=Polynomial.eq_C_of_natDegree_le_zero hPe
  rw[P5,Polynomial.expand_C,mul_zero,
   Polynomial.resultant_C_left (Polynomial.expand R 2 G) 0 (2*dg2) (Pe.coeff 0),
   Polynomial.resultant_C_left G 0 dg2 (Pe.coeff 0)]
  simp[pow_mul']
 .have h1:=JrP Pe 0 G (2*df2) dg2 (by omega) (by simp;omega) hG
  have h0e:Polynomial.expand R 2 (0:R[X])=0:=map_zero _
  have PL:(0:R[X]) ^ 2=0:=zero_pow (by norm_num)
  rw[h0e,PL,mul_zero,add_zero,add_zero] at h1
  rw[h1]
  obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le hPe
  have O0:2*df2=(Pe.natDegree+Pe.natDegree)+2*c:=by omega
  rw[sq,O0,Polynomial.resultant_add_left_deg (Pe*Pe) G (Pe.natDegree+Pe.natDegree) dg2 (2*c)
    Polynomial.natDegree_mul_le,
   Polynomial.resultant_mul_left Pe Pe G dg2 (le_of_eq hG),
   hc,Polynomial.resultant_add_left_deg Pe G Pe.natDegree dg2 c le_rfl]
  ring
end ResultantExpand2
section KerDLocalDecomp
variable {F:Type*} [Field F] [CharP F 2]
private lemma N7:(2:Polynomial F)=0:=by
 rw[show (2:Polynomial F)=C (2:F) by
  rw[show (2:Polynomial F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one],
  CharTwo.two_eq_zero,map_zero]
private lemma Nz:(2:Nd F)=0:=by
 rw[show (2:Nd F)=C (2:Polynomial F) by
  rw[show (2:Nd F)=1+1 by ring,show (2:Polynomial F)=1+1 by ring,map_add,map_one],
  N7,map_zero]
private lemma IAD (a b:Polynomial F):(a+b) ^ 2=a ^ 2+b ^ 2:=by
 calc
  (a+b) ^ 2=a ^ 2+2*a*b+b ^ 2:=by ring
  _=a ^ 2+b ^ 2:=by rw[N7];ring
private lemma HTU (a b:Nd F):(a+b) ^ 2=a ^ 2+b ^ 2:=by
 calc
  (a+b) ^ 2=a ^ 2+2*a*b+b ^ 2:=by ring
  _=a ^ 2+b ^ 2:=by rw[Nz];ring
private lemma Jrm (c:F) (n:ℕ):
  ((C c+X:Polynomial F) ^ 2) ^ n=
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))*X ^ (2*l):=by
 have hsq:(C c+X:Polynomial F) ^ 2=C (c ^ 2)+X ^ 2:=by
  rw[IAD,<-map_pow]
 rw[hsq,add_comm,add_pow]
 apply Finset.sum_congr rfl;intro l _
 rw[<-pow_mul,<-map_pow,mul_assoc,
  show C ((c ^ 2) ^ (n-l))*(Nat.choose n l:Polynomial F)=
   C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)) by simp[mul_comm],mul_comm]
private lemma Jrn (c:F) (n:ℕ):
  ((C (C c)+X:Nd F) ^ 2) ^ n=
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)))*X ^ (2*l):=by
 have hsq:(C (C c)+X:Nd F) ^ 2=C (C (c ^ 2))+X ^ 2:=by
  rw[HTU,<-map_pow,<-map_pow]
 rw[hsq,add_comm,add_pow]
 apply Finset.sum_congr rfl;intro l _
 rw[<-pow_mul,<-map_pow,<-map_pow,mul_assoc,
  show C (C ((c ^ 2) ^ (n-l)))*(Nat.choose n l:Nd F)=
   C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))) by simp[mul_comm],mul_comm]
private noncomputable def K6 (B A:ℕ) (Xo:ℕ ->ℕ ->F):Nd F:=
 ∑ b∈Finset.range (B+1),
  C (∑ a∈Finset.range (A+1),C (Xo a b)*X ^ (2*a))*X ^ b
private lemma K3 (B A:ℕ) (Xo:ℕ ->ℕ ->F) (j i:ℕ):
  ((K6 B A Xo).coeff j).coeff i=
   if j<=B/\i % 2=0/\i/2<=A then Xo (i/2) j else 0:=by
 unfold K6
 rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 by_cases hj:j<=B
 .rw[Finset.sum_eq_single j]
  .rw[if_pos rfl,udi]
   simp_rw[coeff_C_mul_X_pow]
   by_cases hi:i % 2=0/\i/2<=A
   .rw[Finset.sum_eq_single (i/2)]
    .rw[if_pos (by omega),if_pos ⟨hj,hi⟩]
    .intro a _ UA;rw[if_neg (by omega)]
    .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
   .rw[if_neg (by tauto)]
    apply Finset.sum_eq_zero;intro a ha
    have:=Finset.mem_range.mp ha
    rw[if_neg (by omega)]
  .intro b _ UA;rw[if_neg UA.symm,coeff_zero]
  .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
 .rw[if_neg (by tauto)]
  apply Finset.sum_eq_zero;intro b hb
  have:=Finset.mem_range.mp hb
  rw[if_neg (by omega),coeff_zero]
private lemma K9 (P:Nd F) (j:ℕ):
  (Polynomial.expand (Polynomial F) 2 P).coeff j=
   if j % 2=0 then P.coeff (j/2) else 0:=by
 rw[Polynomial.coeff_expand (by norm_num:0<2)]
 by_cases h:2∣j
 .have h0:j % 2=0:=Nat.mod_eq_zero_of_dvd h
  rw[if_pos h,if_pos h0]
 .have h0:¬ j % 2=0:=fun hm=>h (Nat.dvd_of_mod_eq_zero hm)
  rw[if_neg h,if_neg h0]
theorem M6v (Pe Po:Nd F) (m1 m2 M:ℕ)
  (hPe:upY 2 m1 Pe) (MM:upY 2 m2 Po)
  (hm1:M<=2*m1) (hm2:M<=2*m2+2):
  upY 2 M (Pe ^ 2+X*Po ^ 2):=by
 intro j
 rw[coeff_add]
 have MZ:∀ (P:Nd F) (n:ℕ),(P ^ 2).coeff n=
   if n % 2=0 then (P.coeff (n/2)) ^ 2 else 0:=by
  intro P n
  induction P using Polynomial.induction_on' generalizing n with
  | add a b ha hb=>
    rw[HTU,coeff_add,ha,hb,coeff_add]
    split_ifs
    .rw[IAD]
    .simp
  | monomial k c=>
    simp only[monomial_pow,coeff_monomial]
    by_cases h1:n % 2=0
    .by_cases h2:k=n/2
     .subst h2;simp[h1,show n/2*2=n by omega]
     .simp[h1,h2,show k*2≠n by omega]
    .simp[h1,show k*2≠n by omega]
 apply dvd_add
 .rw[MZ]
  split_ifs with hj
  .have h1:=hPe (j/2)
   have h2:X ^ (2*(m1-2*(j/2)))∣(Pe.coeff (j/2)) ^ 2:=by
    rw[pow_mul'];exact pow_dvd_pow_of_dvd h1 2
   exact (pow_dvd_pow X (by omega:M-2*j<=2*(m1-2*(j/2)))).trans h2
  .exact dvd_zero _
 .cases j with
  | zero=>rw[coeff_X_mul_zero];exact dvd_zero _
  | succ j'=>
    rw[coeff_X_mul,MZ]
    split_ifs with hj'
    .have h1:=MM (j'/2)
     have h2:X ^ (2*(m2-2*(j'/2)))∣(Po.coeff (j'/2)) ^ 2:=by
      rw[pow_mul'];exact pow_dvd_pow_of_dvd h1 2
     exact (pow_dvd_pow X (by omega:M-2*(j'+1)<=2*(m2-2*(j'/2)))).trans h2
    .exact dvd_zero _
private lemma uxI (x0 y0 c:F) (a1 b1:ℕ) (i j:ℕ):
  ((VZ x0 y0 (C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then
    c*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2)*
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else 0:=by
 rw[ukZ,ukZ,B05,uoE,B05,uoE,uoE,C6E]
 simp only[C_comp,pow_comp,X_comp,<-map_pow,Jrm,Jrn]
 rw[show C (C c)*
   C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l))*
   (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m))=
   ∑ m∈Finset.range (b1+1),
    C (∑ l∈Finset.range (a1+1),
     C (c*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
      ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
  rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
  rw[<-mul_assoc,<-map_mul,<-map_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1;congr 1;apply Finset.sum_congr rfl;intro l _
  simp only[map_mul];ring]
 rw[udi,udi];simp_rw[coeff_C_mul_X_pow]
 split_ifs with hij
 .rcases hij with ⟨hi,hj⟩
  by_cases hm:j/2<b1+1
  .rw[Finset.sum_eq_single (j/2)]
   .rw[if_pos (by omega),udi]
    by_cases hl:i/2<a1+1
    .rw[Finset.sum_eq_single (i/2)]
     .rw[coeff_C_mul_X_pow,if_pos (by omega)]
     .intro l _ UA;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
     apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
   .intro m _ UA;rw[if_neg (by omega),coeff_zero]
   .intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
  .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
   apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
 .apply Finset.sum_eq_zero;intro m _
  by_cases hmj:j=2*m
  .rw[if_pos hmj,udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
  .rw[if_neg hmj,coeff_zero]
private lemma M9 (x0 y0 c:F) (a1 b1:ℕ) (i j:ℕ):
  ((VZ x0 y0 (C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then
    c*y0*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2)*
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else if i % 2=0/\j % 2=1 then
    c*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2)*
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else 0:=by
 have Ahi:C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=
   X*(C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1):=by ring
 rw[Ahi,ukZ,C6E,add_mul,coeff_add,coeff_add,
  coeff_C_mul,coeff_C_mul]
 rw[uxI x0 y0 c a1 b1 i j]
 cases j with
 | zero=>
   rw[coeff_X_mul_zero]
   simp only[Nat.zero_mod,zero_ne_one,and_false,↓reduceIte,coeff_zero,add_zero,Nat.zero_div,Nat.sub_zero]
   split_ifs<;>ring
 | succ j'=>
   rw[coeff_X_mul,uxI x0 y0 c a1 b1 i j']
   by_cases hi:i % 2=0
   .by_cases hj:(j'+1) % 2=0
    .have hj':j' % 2=1:=by omega
     simp only[hi,hj,hj',and_self,one_ne_zero,and_false,↓reduceIte,add_zero];ring
    .have hj1:(j'+1) % 2=1:=by omega
     have hj':j' % 2=0:=by omega
     have hd:j'/2=(j'+1)/2:=by omega
     simp only[hi,hj,hj1,hj',one_ne_zero,true_and,and_self,and_false,↓reduceIte,mul_zero,zero_add,hd]
   .simp only[hi,false_and,↓reduceIte,mul_zero,add_zero]
private lemma IC3 (x0 y0 c:F) (a1 b1:ℕ) (i j:ℕ):
  ((VZ x0 y0 (C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then
    c*x0*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2)*
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else if i % 2=1/\j % 2=0 then
    c*(Nat.choose a1 (i/2):F)*(x0 ^ 2) ^ (a1-i/2)*
     ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2))
   else 0:=by
 have Ahi:C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=
   C X*(C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1):=by ring
 rw[Ahi,ukZ,B05,X_comp,coeff_C_mul,add_mul,coeff_add,coeff_C_mul]
 rw[uxI x0 y0 c a1 b1 i j]
 cases i with
 | zero=>
   rw[coeff_X_mul_zero]
   simp only[Nat.zero_mod,zero_ne_one,false_and,↓reduceIte,add_zero,Nat.zero_div,Nat.sub_zero]
   split_ifs<;>ring
 | succ i'=>
   rw[coeff_X_mul,uxI x0 y0 c a1 b1 i' j]
   by_cases hj:j % 2=0
   .by_cases hi:(i'+1) % 2=0
    .have hi':i' % 2=1:=by omega
     simp only[hi,hi',hj,and_self,one_ne_zero,false_and,↓reduceIte,add_zero];ring
    .have hi1:(i'+1) % 2=1:=by omega
     have hi':i' % 2=0:=by omega
     have hd:i'/2=(i'+1)/2:=by omega
     simp only[hi,hi1,hi',hj,one_ne_zero,and_true,and_self,false_and,↓reduceIte,mul_zero,zero_add,hd]
   .simp only[hj,and_false,↓reduceIte,mul_zero,add_zero]
private lemma F9s {ι:Type*} (S:Finset ι) (x0 y0:F) (g:ι ->Nd F):
  VZ x0 y0 (∑ e∈S,g e)=∑ e∈S,VZ x0 y0 (g e):=by
 classical
 induction S using Finset.induction_on with
 | empty=>unfold VZ;simp
 | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
private lemma K4 (x0 y0:F):∀ (a1 b1 a0 b0:ℕ) (c:F),
  (∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
   (Nat.choose a1 a':F)*(x0 ^ 2) ^ (a1-a')*
    ((Nat.choose b1 b':F)*(y0 ^ 2) ^ (b1-b'))*
    (if a0=a'/\b0=b' then c else 0))=
  c*((Nat.choose a1 a0:F)*(x0 ^ 2) ^ (a1-a0)*
   ((Nat.choose b1 b0:F)*(y0 ^ 2) ^ (b1-b0))):=by
 intro a1 b1 a0 b0 c
 by_cases ha:a0<=a1<;>by_cases hb:b0<=b1
 .rw[Finset.sum_eq_single a0,Finset.sum_eq_single b0]
  .simp;ring
  .intro b' _ UA;simp[UA.symm]
  .intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
  .intro a' _ UA;apply Finset.sum_eq_zero;intro b' _;simp[UA.symm]
  .intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b0) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' hb'
  have:=Finset.mem_range.mp hb';simp[show b0≠b' by omega]
 .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a0) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro a' ha';apply Finset.sum_eq_zero;intro b' _
  have:=Finset.mem_range.mp ha';simp[show a0≠a' by omega]
 .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a0) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro a' ha';apply Finset.sum_eq_zero;intro b' _
  have:=Finset.mem_range.mp ha';simp[show a0≠a' by omega]
private lemma Lg {k1 r1:ℕ} (hr:r1<2) (h:k1+r1<=1):
 (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
private lemma K7 {k1 r1:ℕ} (hr:r1<2) (h:k1+r1<=2):
 (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=2/\r1=0)\/(k1=0/\r1=1)\/(k1=1/\r1=1):=by omega
private theorem L8 (c:F) (a1 b1:ℕ):
  C (C (C c))*((C (C (X:Polynomial F)) ^ 2) ^ a1*(C (X:Nd F) ^ 2) ^ b1)=
  C (C (C c)*C ((X:Polynomial F) ^ 2) ^ a1*((X:Nd F) ^ 2) ^ b1):=by
  simp only [map_mul,map_pow];ring
private theorem Lo (c:F) (a1 b1:ℕ):
  C (C (C c))*((X:Wa F)*(C (C (X:Polynomial F)) ^ 2) ^ a1*(C (X:Nd F) ^ 2) ^ b1)=
  (X:Wa F)*C (C (C c)*C ((X:Polynomial F) ^ 2) ^ a1*((X:Nd F) ^ 2) ^ b1):=by
  simp only [map_mul,map_pow];ring
private theorem N9 (c:F) (a1 b1:ℕ):
  C (C (C c))*((X:Wa F)*(X:Wa F)*(C (C (X:Polynomial F)) ^ 2) ^ a1*(C (X:Nd F) ^ 2) ^ b1)=
  (X:Wa F)*((X:Wa F)*C (C (C c)*C ((X:Polynomial F) ^ 2) ^ a1*((X:Nd F) ^ 2) ^ b1)):=by
  simp only [map_mul,map_pow];ring
private theorem L9 (c:F) (a1 b1:ℕ):
  C (C (C c))*((C (X:Nd F)+C (C (X:Polynomial F))*(X:Wa F))*(C (C (X:Polynomial F)) ^ 2) ^ a1*(C (X:Nd F) ^ 2) ^ b1)=
  C (C (C c)*(X:Nd F)*C ((X:Polynomial F) ^ 2) ^ a1*((X:Nd F) ^ 2) ^ b1)+
  (X:Wa F)*C (C (C c)*C (X:Polynomial F)*C ((X:Polynomial F) ^ 2) ^ a1*((X:Nd F) ^ 2) ^ b1):=by
  simp only [map_mul,map_pow,map_add];ring
private theorem Mc (c:F) (a1 b1:ℕ):
  C (C (C c))*((X:Wa F)*(C (X:Nd F)+C (C (X:Polynomial F))*(X:Wa F))*(C (C (X:Polynomial F)) ^ 2) ^ a1*(C (X:Nd F) ^ 2) ^ b1)=
  (X:Wa F)*C (C (C c)*(X:Nd F)*C ((X:Polynomial F) ^ 2) ^ a1*((X:Nd F) ^ 2) ^ b1)+
  (X:Wa F)*((X:Wa F)*C (C (C c)*C (X:Polynomial F)*C ((X:Polynomial F) ^ 2) ^ a1*((X:Nd F) ^ 2) ^ b1)):=by
  simp only [map_mul,map_pow,map_add];ring
theorem SNi {wY Mg k:ℕ} (hwY:0<wY) (x0 y0:F)
  (WZ:UK wY Mg 1 ->F)
  (Amv:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF x0 y0 e.1) k):
  let XB:Wa F:=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  ∃ Pe Po:Nd F,
   VZ x0 y0 (XB.coeff 0)*C X+VZ x0 y0 (XB.coeff 1)*X=
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po/\
   2*Pe.natDegree<=(XB.coeff 0).natDegree/\
   2*Po.natDegree<=(XB.coeff 1).natDegree/\
   upY 2 (2*k+1) Pe/\
   upY 2 (2*k) Po/\
   upY 2 (4*k+2) (Pe ^ 2+X*Po ^ 2):=by
 intro XB
 let A0 (a' b':ℕ):F:=
  ∑ e:UK wY Mg 1,
   if e.1.1=0/\e.1.2.1=0 then
    WZ e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    WZ e*y0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let A1 (a' b':ℕ):F:=
  ∑ e:UK wY Mg 1,
   if e.1.1=1/\e.1.2.1=0 then
    WZ e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    WZ e*x0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let C0 (a' b':ℕ):F:=
  ∑ e:UK wY Mg 1,
   if e.1.1=0/\e.1.2.1=1 then
    WZ e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 have C9g:∀ idx:AAY k 1,
   (∑ e:UK wY Mg 1,WZ e*ugP k 1 x0 y0 e.1 idx)=0:=by
  apply u4l k 1
  have CRv:AHM ((∑ e:UK wY Mg 1,YS (WZ e)*udF x0 y0 e.1) -
    ∑ idx:AAY k 1,YS (∑ e:UK wY Mg 1,WZ e*ugP k 1 x0 y0 e.1 idx)*
     udE idx.1) k:=by
   have Ahi:(∑ e:UK wY Mg 1,YS (WZ e)*udF x0 y0 e.1) -
     ∑ idx:AAY k 1,YS (∑ e:UK wY Mg 1,WZ e*ugP k 1 x0 y0 e.1 idx)*
      udE idx.1=
     ∑ e:UK wY Mg 1,YS (WZ e)*
      (udF x0 y0 e.1 -
       ∑ idx:AAY k 1,YS (ugP k 1 x0 y0 e.1 idx)*udE idx.1):=by
    simp_rw[YS,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<-Finset.sum_sub_distrib (G:=AHu F)]
    apply Finset.sum_congr rfl;intro e _
    have hms:∀ x y z:AHu F,x*(y-z)=x*y-x*z:=fun x y z=>
     eq_sub_of_add_eq (G:=AHu F) (by rw[<-mul_add,sub_add_cancel (G:=AHu F)])
    rw[hms];refine congrArg₂ (· -·) rfl ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[Ahi]
   have GWo:∀ (S:Finset (UK wY Mg 1)) (g:UK wY Mg 1 ->AHu F),
     (∀ e∈S,AHM (g e) k) ->AHM (∑ e∈S,g e) k:=by
    intro S g hg;classical
    induction S using Finset.induction_on with
    | empty=>simp[u3K]
    | insert a S ha ih=>
      rw[Finset.sum_insert ha]
      exact uwI (hg a (Finset.mem_insert_self _ _)) (ih fun y hy=>hg y (Finset.mem_insert_of_mem hy))
   apply GWo;intro e _
   have AEr:=(uew wY Mg 1 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I k 1 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
  have AZ0:=uxQ Amv CRv
  rwa [sub_sub_cancel (G:=AHu F)] at AZ0
 have B9D:∀ (q j a' b':ℕ) (idx:AAY k 1),j<2 ->
   ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj
  cases a' with
  | zero=>rfl
  | succ a''=>
    unfold ufB
    by_cases hlt:q+(a''+1)+b'<k
    .simp[show ¬ (q+(a''+1)+b'>=k) by omega,hj]
    .rw[if_pos (by omega)]
     have UA:idx.1≠(q,j,a''+1,b'):=by
      rcases idx with ⟨⟨q',j',a0,b0⟩,CEo⟩
      intro heq
      have h2:=((ujg k 1 q' j' a0 b0).mp CEo).2.1
      simp only[Prod.mk.injEq] at heq
      rcases heq with ⟨rfl,rfl,rfl,rfl⟩
      omega
     simp[UA]
 have GUw:∀ a' b',a'+b'<k ->A0 a' b'=0:=by
  intro a' b' hlt
  have AEr:(0,0,a',b')∈uvv k 1:=
   (ujg k 1 0 0 a' b').mpr ⟨by decide,by omega,Or.inl (by decide)⟩
  let idx:AAY k 1:=⟨(0,0,a',b'),AEr⟩
  rw[<-C9g idx];dsimp[A0];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases Lg hm.1 hm.2.1 with
   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[true_and,↓reduceIte,B9D 0 0 _ _ idx (by decide),idx,Prod.mk.injEq]
   have single:=K4 x0 y0 a1 b1 a' b' (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at single ⊢
   rw[single];ring
  .simp[B9D 0 1 _ _ idx (by decide),idx]
  .simp only[true_and,zero_ne_one,one_ne_zero,and_false,false_and,↓reduceIte,
    B9D 0 0 _ _ idx (by decide),B9D 0 1 _ _ idx (by decide),B9D 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,add_zero]
   have single:=K4 x0 y0 a1 b1 a' b' y0
   have Ln:∀ u v:ℕ,y0*(if a'=u/\b'=v then (1:F) else 0)=
     if a'=u/\b'=v then y0 else 0:=fun u v=>by split_ifs<;>simp
   simp only[Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Ln]
   rw[single];ring
 have EqR:∀ a' b',a'+b'<k ->A1 a' b'=0:=by
  intro a' b' hlt
  have AEr:(0,1,a',b')∈uvv k 1:=
   (ujg k 1 0 1 a' b').mpr ⟨by decide,by omega,Or.inl (by decide)⟩
  let idx:AAY k 1:=⟨(0,1,a',b'),AEr⟩
  rw[<-C9g idx];dsimp[A1];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases Lg hm.1 hm.2.1 with
   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp[B9D 0 0 _ _ idx (by decide),idx]
  .simp only[true_and,↓reduceIte,B9D 0 1 _ _ idx (by decide),idx,Prod.mk.injEq]
   have single:=K4 x0 y0 a1 b1 a' b' (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at single ⊢
   rw[single];ring
  .simp only[true_and,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,
    B9D 0 0 _ _ idx (by decide),B9D 0 1 _ _ idx (by decide),B9D 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have single:=K4 x0 y0 a1 b1 a' b' x0
   have Ln:∀ u v:ℕ,x0*(if a'=u/\b'=v then (1:F) else 0)=
     if a'=u/\b'=v then x0 else 0:=fun u v=>by split_ifs<;>simp
   simp only[Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Ln]
   rw[single];ring
 have DD8:∀ i j,((VZ x0 y0 (XB.coeff 0)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have hf0:XB.coeff 0=∑ e:UK wY Mg 1,
    if e.1.1=0/\e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (WZ e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
   rcases Lg hm.1 hm.2.1 with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     L8 (WZ ⟨(0,0,b1,a1),he⟩) a1 b1,coeff_C,if_pos rfl]
   .simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:Wa F),p*(X*q*r)=X*(p*q*r) by intro p q r;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
   .simp only[one_ne_zero,and_false,↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     L9 (WZ ⟨(0,1,b1,a1),he⟩) a1 b1,coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  rw[hf0,F9s,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2) else 0)=
    ∑ e:UK wY Mg 1,
     if e.1.1=0/\e.1.2.1=0 then
      (if i % 2=0/\j % 2=0 then WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then WZ e*y0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if i % 2=0/\j % 2=1 then WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else 0:=by
   dsimp[A0,C0];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  by_cases he1:e.1.1=0/\e.1.2.1=0
  .simp only[he1,↓reduceIte]
   exact uxI x0 y0 (WZ e) e.1.2.2.2 e.1.2.2.1 i j
  .by_cases he2:e.1.1=0/\e.1.2.1=1
   .simp only[he1,he2,↓reduceIte]
    exact M9 x0 y0 (WZ e) e.1.2.2.2 e.1.2.2.1 i j
   .simp only[he1,he2,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 have DZh:∀ i j,((VZ x0 y0 (XB.coeff 1)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have hf1:XB.coeff 1=∑ e:UK wY Mg 1,
    if e.1.1=1/\e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (WZ e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
   rcases Lg hm.1 hm.2.1 with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     L8 (WZ ⟨(0,0,b1,a1),he⟩) a1 b1,coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     Lo (WZ ⟨(1,0,b1,a1),he⟩) a1 b1,coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[zero_ne_one,false_and,↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     L9 (WZ ⟨(0,1,b1,a1),he⟩) a1 b1,coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  rw[hf1,F9s,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2) else 0)=
    ∑ e:UK wY Mg 1,
     if e.1.1=1/\e.1.2.1=0 then
      (if i % 2=0/\j % 2=0 then WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then WZ e*x0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if i % 2=1/\j % 2=0 then WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else 0:=by
   dsimp[A1,C0];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  by_cases he1:e.1.1=1/\e.1.2.1=0
  .simp only[he1,↓reduceIte]
   exact uxI x0 y0 (WZ e) e.1.2.2.2 e.1.2.2.1 i j
  .by_cases he2:e.1.1=0/\e.1.2.1=1
   .simp only[he1,he2,↓reduceIte]
    exact IC3 x0 y0 (WZ e) e.1.2.2.2 e.1.2.2.1 i j
   .simp only[he1,he2,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 have L5:∀ g:Nd F,(VZ x0 y0 g).natDegree<=g.natDegree:=by
  intro g;unfold VZ
  refine natDegree_comp_le.trans ?_
  have h1:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=g.natDegree:=natDegree_map_le
  have h2:(C (C y0)+X:Nd F).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[h1,h2]
 have L6:∀ a' b',(XB.coeff 0).natDegree/2<b' ->A0 a' b'=0:=by
  intro a' b' hb
  have h0:=DD8 (2*a') (2*b')
  have hle:=L5 (XB.coeff 0)
  have hz:(VZ x0 y0 (XB.coeff 0)).coeff (2*b')=0:=
   Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have L7:∀ a' b',(XB.coeff 1).natDegree/2<b' ->A1 a' b'=0:=by
  intro a' b' hb
  have h0:=DZh (2*a') (2*b')
  have hle:=L5 (XB.coeff 1)
  have hz:(VZ x0 y0 (XB.coeff 1)).coeff (2*b')=0:=
   Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have N1:∀ a' b',Mg/2<a' ->A0 a' b'=0:=by
  intro a' b' ha;dsimp[A0];apply Finset.sum_eq_zero;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  have ha1:a1<a':=by omega
  split_ifs<;>simp[Nat.choose_eq_zero_of_lt ha1]
 have O2:∀ a' b',Mg/2<a' ->A1 a' b'=0:=by
  intro a' b' ha;dsimp[A1];apply Finset.sum_eq_zero;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  have ha1:a1<a':=by omega
  split_ifs<;>simp[Nat.choose_eq_zero_of_lt ha1]
 let Pe:Nd F:=C X*K6 ((XB.coeff 0).natDegree/2) (Mg/2) A0
 let Po:Nd F:=K6 ((XB.coeff 1).natDegree/2) (Mg/2) A1
 have M5:VZ x0 y0 (XB.coeff 0)*C X+VZ x0 y0 (XB.coeff 1)*X=
   Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po:=by
  ext j i
  have M8:(X*Polynomial.expand (Polynomial F) 2 Po).coeff j=
    if j=0 then 0 else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1):=by
   cases j with | zero=>rw[coeff_X_mul_zero];rfl | succ j'=>rw[coeff_X_mul];simp
  have Nt:(VZ x0 y0 (XB.coeff 1)*X).coeff j=
    if j=0 then 0 else (VZ x0 y0 (XB.coeff 1)).coeff (j-1):=by
   cases j with | zero=>rw[coeff_mul_X_zero];rfl | succ j'=>rw[coeff_mul_X];simp
  rw[coeff_add,coeff_mul_C,Nt,coeff_add,coeff_add,M8,
   K9]
  have Ed6:((VZ x0 y0 (XB.coeff 0)).coeff j*X).coeff i+
    (if j=0 then (0:Polynomial F) else (VZ x0 y0 (XB.coeff 1)).coeff (j-1)).coeff i=
    (if i=0 then 0 else ((VZ x0 y0 (XB.coeff 0)).coeff j).coeff (i-1))+
    (if j=0 then 0 else ((VZ x0 y0 (XB.coeff 1)).coeff (j-1)).coeff i):=by
   congr 1
   .cases i with | zero=>rw[coeff_mul_X_zero];rfl | succ i'=>rw[coeff_mul_X];simp
   .split_ifs<;>simp
  rw[Ed6]
  cases j with
  | zero=>
    simp only[↓reduceIte,add_zero,Nat.zero_mod,Nat.zero_div,coeff_zero]
    dsimp[Pe];rw[coeff_C_mul]
    cases i with
    | zero=>rw[coeff_X_mul_zero];rfl
    | succ i'=>
      rw[coeff_X_mul]
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      rw[DD8 i' 0,K3]
      simp only[Nat.zero_mod,and_true,zero_ne_one,and_false,↓reduceIte,Nat.zero_div]
      by_cases hi:i' % 2=0
      .rw[if_pos hi];by_cases hle:i'/2<=Mg/2
       .rw[if_pos ⟨Nat.zero_le _,hi,hle⟩]
       .rw[if_neg (by tauto),N1 (i'/2) 0 (by omega)]
      .rw[if_neg hi,if_neg (by tauto)]
  | succ j'=>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    rw[DZh i j']
    by_cases hj:(j'+1) % 2=0
    .rw[if_pos hj,K9,if_neg (by omega:¬ j' % 2=0),add_zero]
     dsimp[Pe];rw[coeff_C_mul]
     cases i with
     | zero=>
       rw[coeff_X_mul_zero]
       simp only[↓reduceIte,zero_add]
       rw[if_neg (by omega),if_neg (by omega)]
     | succ i'=>
       rw[coeff_X_mul]
       simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
       rw[DD8 i' (j'+1),K3]
       have hj':j' % 2=1:=by omega
       have EMx:(if (i'+1) % 2=0/\j' % 2=0 then A1 ((i'+1)/2) (j'/2)
         else if (i'+1) % 2=1/\j' % 2=0 then C0 ((i'+1)/2) (j'/2) else 0)=0:=by
        split_ifs<;>first | rfl | omega
       rw[EMx,add_zero]
       by_cases hi:i' % 2=0
       .rw[if_pos ⟨hi,hj⟩]
        by_cases h1:(j'+1)/2<=(XB.coeff 0).natDegree/2
        .by_cases h2:i'/2<=Mg/2
         .rw[if_pos ⟨h1,hi,h2⟩]
         .rw[if_neg (by tauto),N1 (i'/2) ((j'+1)/2) (by omega)]
        .rw[if_neg (by tauto),L6 (i'/2) ((j'+1)/2) (by omega)]
       .rw[if_neg (by tauto),if_neg (by tauto),if_neg (by tauto)]
    .have hj':j' % 2=0:=by omega
     rw[if_neg hj,K9,if_pos hj',zero_add]
     dsimp[Po];rw[K3]
     cases i with
     | zero=>
       simp only[hj',↓reduceIte,zero_add,Nat.zero_mod,zero_ne_one,false_and,eq_self,true_and,Nat.zero_div,zero_le,and_true]
       by_cases h1:j'/2<=(XB.coeff 1).natDegree/2
       .rw[if_pos h1]
       .rw[if_neg h1,L7 0 (j'/2) (by omega)]
     | succ i'=>
       simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
       rw[DD8 i' (j'+1)]
       by_cases hi:(i'+1) % 2=0
       .have hi':i' % 2=1:=by omega
        rw[if_neg (by omega),if_neg (by omega),zero_add,if_pos ⟨hi,hj'⟩]
        by_cases h1:j'/2<=(XB.coeff 1).natDegree/2
        .by_cases h2:(i'+1)/2<=Mg/2
         .rw[if_pos ⟨h1,hi,h2⟩]
         .rw[if_neg (by tauto),O2 ((i'+1)/2) (j'/2) (by omega)]
        .rw[if_neg (by tauto),L7 ((i'+1)/2) (j'/2) (by omega)]
       .have hi':i' % 2=0:=by omega
        have hdiv:i'/2=(i'+1)/2:=by omega
        have On:(j'+1)/2=j'/2:=by omega
        rw[if_neg (by omega),if_pos ⟨hi',show (j'+1) % 2=1 by omega⟩,
         if_neg (by omega),if_pos ⟨show (i'+1) % 2=1 by omega,hj'⟩,
         if_neg (by tauto),hdiv,On]
        exact CharTwo.add_self_eq_zero _
 have Ls:2*Pe.natDegree<=(XB.coeff 0).natDegree:=by
  have hle:Pe.natDegree<=(XB.coeff 0).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   ext i;dsimp[Pe];rw[coeff_C_mul]
   cases i with
   | zero=>rw[coeff_X_mul_zero]
   | succ i'=>rw[coeff_X_mul,K3,if_neg (by omega)]
  omega
 have Lw:2*Po.natDegree<=(XB.coeff 1).natDegree:=by
  have hle:Po.natDegree<=(XB.coeff 1).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   ext i;dsimp[Po];rw[K3];simp[show ¬ j<=(XB.coeff 1).natDegree/2 by omega]
  omega
 have FGj:upY 2 (2*k+1) Pe:=by
  intro j;rw[X_pow_dvd_iff];intro i hi
  dsimp[Pe];rw[coeff_C_mul]
  cases i with
  | zero=>rw[coeff_X_mul_zero]
  | succ i'=>
    rw[coeff_X_mul]
    simp only[K3]
    split_ifs with h
    .exact GUw (i'/2) j (by omega)
    .rfl
 have LC:upY 2 (2*k) Po:=by
  intro j;rw[X_pow_dvd_iff];intro i hi
  dsimp[Po];rw[K3]
  split_ifs with h
  .exact EqR (i/2) j (by omega)
  .rfl
 exact ⟨Pe,Po,M5,Ls,Lw,FGj,LC,
  M6v Pe Po (2*k+1) (2*k) (4*k+2) FGj LC (by omega) (by omega)⟩
private theorem P7 (XB:Wa F) (k Mg:ℕ) (x0 y0:F):∀ (A0 A1 A2 C0 C1:ℕ ->ℕ ->F),
   (∀ i j,((VZ x0 y0 (XB.coeff 0)).coeff j).coeff i=
    if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2) else 0) ->
   (∀ i j,((VZ x0 y0 (XB.coeff 1)).coeff j).coeff i=
    if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C1 (i/2) (j/2) else 0) ->
   (∀ i j,((VZ x0 y0 (XB.coeff 2)).coeff j).coeff i=
    if i % 2=0/\j % 2=0 then A2 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C1 (i/2) (j/2) else 0) ->
   (∀ a' b',(XB.coeff 0).natDegree/2<b' ->A0 a' b'=0) ->
   (∀ a' b',(XB.coeff 1).natDegree/2<b' ->A1 a' b'=0) ->
   (∀ a' b',(XB.coeff 2).natDegree/2<b' ->A2 a' b'=0) ->
   (∀ a' b',Mg/2<a' ->A0 a' b'=0/\A1 a' b'=0/\A2 a' b'=0) ->
   (∀ a0,a0<k ->A0 a0 0=0) ->
   (∀ b0,b0<k ->A2 0 b0=0) ->
   (∀ a0 b0,a0+b0+1<k ->A0 a0 (b0+1)+A2 (a0+1) b0=0) ->
   (∀ a0 b0,a0+b0<k ->A1 a0 b0=0) ->
   ∃ Pe Po:Nd F,
    VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+
     VZ x0 y0 (XB.coeff 1)*(C X*X)+
     VZ x0 y0 (XB.coeff 2)*X ^ 2=
     Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po/\
    2*Pe.natDegree<=max (XB.coeff 0).natDegree ((XB.coeff 2).natDegree+2)/\
    2*Po.natDegree<=(XB.coeff 1).natDegree/\
    upY 2 (2*k+2) Pe/\
    upY 2 (2*k+1) Po/\
    upY 2 (4*k+4) (Pe ^ 2+X*Po ^ 2):=by
  intro A0 A1 A2 C0 C1 DD8 DZh K8 L6 L7 LR Kj LL LP LI EqR
  let Pe:Nd F:=
   C (X ^ 2)*K6 ((XB.coeff 0).natDegree/2) (Mg/2) A0+
   X*K6 ((XB.coeff 2).natDegree/2) (Mg/2) A2
  let Po:Nd F:=
   C X*K6 ((XB.coeff 1).natDegree/2) (Mg/2) A1
  have M5:VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+
    VZ x0 y0 (XB.coeff 1)*(C X*X)+
    VZ x0 y0 (XB.coeff 2)*X ^ 2=
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po:=by
   ext j i
   have hL1:(((VZ x0 y0 (XB.coeff 0)*C (X ^ 2)).coeff j).coeff i)=
     if 2<=i then ((VZ x0 y0 (XB.coeff 0)).coeff j).coeff (i-2) else 0:=by
    rw[coeff_mul_C,mul_comm,coeff_X_pow_mul']
   have PR:(((VZ x0 y0 (XB.coeff 1)*(C X*X)).coeff j).coeff i)=
     if 1<=i/\1<=j then ((VZ x0 y0 (XB.coeff 1)).coeff (j-1)).coeff (i-1) else 0:=by
    rw[<-mul_assoc]
    cases j with
    | zero=>rw[coeff_mul_X_zero,coeff_zero];simp
    | succ j'=>
      rw[coeff_mul_X,coeff_mul_C]
      cases i with
      | zero=>rw[coeff_mul_X_zero];simp
      | succ i'=>rw[coeff_mul_X];simp
   have Pn:(((VZ x0 y0 (XB.coeff 2)*X ^ 2).coeff j).coeff i)=
     if 2<=j then ((VZ x0 y0 (XB.coeff 2)).coeff (j-2)).coeff i else 0:=by
    rw[mul_comm,coeff_X_pow_mul'];split_ifs<;>simp
   have M8:(X*Polynomial.expand (Polynomial F) 2 Po).coeff j=
     if j=0 then 0 else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1):=by
    cases j with | zero=>rw[coeff_X_mul_zero];rfl | succ j'=>rw[coeff_X_mul];simp
   rw[coeff_add,coeff_add,coeff_add,coeff_add,hL1,PR,Pn,coeff_add,coeff_add,
    M8,K9]
   have N2:∀ j0 i0,(Pe.coeff j0).coeff i0=
     (if i0 % 2=0/\2<=i0 then A0 (i0/2-1) j0 else 0)+
     (if i0 % 2=0/\1<=j0 then A2 (i0/2) (j0-1) else 0):=by
    intro j0 i0;dsimp[Pe]
    simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
    apply congrArg₂ (·+·)
    .split_ifs with h1 h2
     .rw[K3]
      have hdiv:(i0-2)/2=i0/2-1:=by omega
      rw[hdiv]
      by_cases ha:i0/2-1<=Mg/2
      .by_cases hb:j0<=(XB.coeff 0).natDegree/2
       .rw[if_pos ⟨hb,by omega,ha⟩]
       .rw[if_neg (by tauto),L6 _ _ (by omega)]
      .rw[if_neg (by tauto),(Kj _ _ (by omega)).1]
     .rw[K3,if_neg (by omega)]
     .omega
     .rfl
    .cases j0 with
     | zero=>rw[coeff_X_mul_zero,coeff_zero];simp
     | succ j0'=>
       rw[coeff_X_mul]
       simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,le_add_iff_nonneg_left,zero_le,and_true,
        K3]
       by_cases hi0:i0 % 2=0
       .rw[if_pos hi0]
        by_cases ha:i0/2<=Mg/2
        .by_cases hb:j0'<=(XB.coeff 2).natDegree/2
         .rw[if_pos ⟨hb,hi0,ha⟩]
         .rw[if_neg (by tauto),LR _ _ (by omega)]
        .rw[if_neg (by tauto),(Kj _ _ (by omega)).2.2]
       .rw[if_neg hi0,if_neg (by tauto)]
   have N4:∀ j0 i0,(Po.coeff j0).coeff i0=
     if i0 % 2=1 then A1 (i0/2) j0 else 0:=by
    intro j0 i0;dsimp[Po];rw[coeff_C_mul]
    cases i0 with
    | zero=>rw[coeff_X_mul_zero];simp
    | succ i0'=>
      rw[coeff_X_mul]
      simp only[K3]
      by_cases hi0:(i0'+1) % 2=1
      .rw[if_pos hi0]
       have hd:i0'/2=(i0'+1)/2:=by omega
       rw[hd]
       by_cases ha:(i0'+1)/2<=Mg/2
       .by_cases hb:j0<=(XB.coeff 1).natDegree/2
        .rw[if_pos ⟨hb,by omega,ha⟩]
        .rw[if_neg (by tauto),L7 _ _ (by omega)]
       .rw[if_neg (by tauto),(Kj _ _ (by omega)).2.1]
      .rw[if_neg hi0,if_neg (by omega)]
   rcases (show (i % 2=0/\j % 2=0)\/(i % 2=1/\j % 2=0) \/
     (i % 2=0/\j % 2=1)\/(i % 2=1/\j % 2=1) by omega) with
    ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
   ·
    rw[if_pos hj]
    have Lx:(if j=0 then (0:Polynomial F) else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1)).coeff i=0:=by
     cases j with
     | zero=>simp
     | succ j'=>simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];rw[K9,if_neg (by omega),coeff_zero]
    rw[Lx,add_zero,N2 (j/2) i]
    have Drq:(if 1<=i/\1<=j then ((VZ x0 y0 (XB.coeff 1)).coeff (j-1)).coeff (i-1) else 0)=0:=by
     split_ifs with h1
     .rw[DZh];split_ifs<;>first | rfl | omega
     .rfl
    rw[Drq,add_zero]
    apply congrArg₂ (·+·)
    .split_ifs with h1 h2
     .rw[DD8,if_pos (by omega)];congr 1<;>omega
     .omega
     .omega
     .rfl
    .split_ifs with h1 h2
     .rw[K8,if_pos (by omega)];congr 1<;>omega
     .omega
     .omega
     .rfl
   ·
    rw[if_pos hj]
    have Lx:(if j=0 then (0:Polynomial F) else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1)).coeff i=0:=by
     cases j with
     | zero=>simp
     | succ j'=>simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];rw[K9,if_neg (by omega),coeff_zero]
    rw[Lx,add_zero,N2 (j/2) i]
    simp only[show ¬ i % 2=0 by omega,false_and,↓reduceIte,add_zero]
    have h1:(if 2<=i then ((VZ x0 y0 (XB.coeff 0)).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h;· rw[DD8];split_ifs<;>first | rfl | omega
     .rfl
    rw[h1,zero_add]
    by_cases hj2:2<=j
    .rw[if_pos ⟨by omega,by omega⟩,if_pos hj2,DZh,K8]
     rw[if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
     rw[show (i-1)/2=i/2 by omega,show (j-1)/2=(j-2)/2 by omega]
     exact CharTwo.add_self_eq_zero _
    .have hj0:j=0:=by omega
     subst hj0;simp
   ·
    rw[if_neg (by omega:¬ j % 2=0),coeff_zero,zero_add]
    have hj1:1<=j:=by omega
    cases j with
    | zero=>omega
    | succ j'=>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,K9,
       show j' % 2=0 by omega,N4,show ¬ i % 2=1 by omega]
      have h3:(if 2<=j'+1 then ((VZ x0 y0 (XB.coeff 2)).coeff (j'+1-2)).coeff i else 0)=0:=by
       split_ifs with h;· rw[K8];split_ifs<;>first | rfl | omega
       .rfl
      rw[h3,add_zero]
      by_cases hi2:2<=i
      .rw[if_pos hi2,if_pos ⟨by omega,hj1⟩,DD8,DZh]
       rw[if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
       rw[show (i-2)/2=(i-1)/2 by omega,show (j'+1)/2=j'/2 by omega]
       exact CharTwo.add_self_eq_zero _
      .have hi0:i=0:=by omega
       subst hi0;simp
   ·
    rw[if_neg (by omega:¬ j % 2=0),coeff_zero,zero_add]
    cases j with
    | zero=>omega
    | succ j'=>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,K9,
       show j' % 2=0 by omega,N4,hi]
      have h1:(if 2<=i then ((VZ x0 y0 (XB.coeff 0)).coeff (j'+1)).coeff (i-2) else 0)=0:=by
       split_ifs with h;· rw[DD8];split_ifs<;>first | rfl | omega
       .rfl
      have h3:(if 2<=j'+1 then ((VZ x0 y0 (XB.coeff 2)).coeff (j'+1-2)).coeff i else 0)=0:=by
       split_ifs with h;· rw[K8];split_ifs<;>first | rfl | omega
       .rfl
      rw[h1,h3,zero_add,add_zero,if_pos ⟨by omega,by omega⟩,DZh,if_pos (by omega)]
      rw[show (i-1)/2=i/2 by omega]
  have Ls:2*Pe.natDegree<=max (XB.coeff 0).natDegree ((XB.coeff 2).natDegree+2):=by
   have hle:Pe.natDegree<=max ((XB.coeff 0).natDegree/2) ((XB.coeff 2).natDegree/2+1):=by
    rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
    ext i;dsimp[Pe];simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
    have h1:(if 2<=i then ((K6 ((XB.coeff 0).natDegree/2) (Mg/2) A0).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h;· rw[K3,if_neg (by omega)]
     .rfl
    have h2:((X*K6 ((XB.coeff 2).natDegree/2) (Mg/2) A2).coeff j).coeff i=0:=by
     cases j with | zero=>rw[coeff_X_mul_zero,coeff_zero] | succ j'=>rw[coeff_X_mul,K3,if_neg (by omega)]
    rw[h1,h2,add_zero]
   omega
  have Lw:2*Po.natDegree<=(XB.coeff 1).natDegree:=by
   have hle:Po.natDegree<=(XB.coeff 1).natDegree/2:=by
    rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
    ext i;dsimp[Po];rw[coeff_C_mul]
    cases i with | zero=>rw[coeff_X_mul_zero] | succ i'=>rw[coeff_X_mul,K3,if_neg (by omega)]
   omega
  have FGj:upY 2 (2*k+2) Pe:=by
   intro j;rw[X_pow_dvd_iff];intro i hi
   dsimp[Pe];simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
   by_cases hi_ev:i % 2=0
   .by_cases hi2:2<=i
    .cases j with
     | zero=>
       rw[coeff_X_mul_zero]
       simp only[hi2,↓reduceIte,coeff_zero,add_zero,K3]
       split_ifs with h
       .exact LL ((i-2)/2) (by omega)
       .rfl
     | succ j'=>
       rw[coeff_X_mul]
       simp only[hi2,↓reduceIte,K3]
       have h1:(if j'+1<=(XB.coeff 0).natDegree/2/\(i-2) % 2=0/\(i-2)/2<=Mg/2 then
         A0 ((i-2)/2) (j'+1) else 0)=A0 (i/2-1) (j'+1):=by
        rw[show (i-2)/2=i/2-1 by omega]
        split_ifs with h
        .rfl
        .symm;by_cases hb:j'+1<=(XB.coeff 0).natDegree/2
         .exact (Kj _ _ (by omega)).1
         .exact L6 _ _ (by omega)
       have h2:(if j'<=(XB.coeff 2).natDegree/2/\i % 2=0/\i/2<=Mg/2 then
         A2 (i/2) j' else 0)=A2 (i/2) j':=by
        split_ifs with h
        .rfl
        .symm;by_cases hb:j'<=(XB.coeff 2).natDegree/2
         .exact (Kj _ _ (by omega)).2.2
         .exact LR _ _ (by omega)
       rw[h1,h2,show i/2=(i/2-1)+1 by omega]
       exact LI (i/2-1) j' (by omega)
    .have hi0:i=0:=by omega
     subst hi0
     rw[if_neg (by omega),zero_add]
     cases j with
     | zero=>rw[coeff_X_mul_zero,coeff_zero]
     | succ j'=>
       rw[coeff_X_mul]
       simp only[K3]
       split_ifs with h
       .exact LP j' (by omega)
       .rfl
   .have h1:(if 2<=i then ((K6 ((XB.coeff 0).natDegree/2) (Mg/2) A0).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h;· rw[K3,if_neg (by omega)]
     .rfl
    have h2:((X*K6 ((XB.coeff 2).natDegree/2) (Mg/2) A2).coeff j).coeff i=0:=by
     cases j with | zero=>rw[coeff_X_mul_zero,coeff_zero] | succ j'=>rw[coeff_X_mul,K3,if_neg (by omega)]
    rw[h1,h2,add_zero]
  have LC:upY 2 (2*k+1) Po:=by
   intro j;rw[X_pow_dvd_iff];intro i hi
   dsimp[Po];rw[coeff_C_mul]
   cases i with
   | zero=>rw[coeff_X_mul_zero]
   | succ i'=>
     rw[coeff_X_mul]
     simp only[K3]
     split_ifs with h
     .exact EqR (i'/2) j (by omega)
     .rfl
  exact ⟨Pe,Po,M5,Ls,Lw,FGj,LC,
   M6v Pe Po (2*k+2) (2*k+1) (4*k+4) FGj LC (by omega) (by omega)⟩
theorem IB4 {wY Mg k:ℕ} (hwY:0<wY) (x0 y0:F)
  (WZ:UK wY Mg 2 ->F)
  (Amv:AHM (∑ e:UK wY Mg 2,YS (WZ e)*udF x0 y0 e.1) k):
  let XB:Wa F:=∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1
  BR8 x0 y0 (XB.coeff 0) (2*k-2)/\
  BR8 x0 y0 (XB.coeff 1) (2*k-1)/\
  BR8 x0 y0 (XB.coeff 2) (2*k-2)/\
  ∃ Pe Po:Nd F,
   VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+
    VZ x0 y0 (XB.coeff 1)*(C X*X)+
    VZ x0 y0 (XB.coeff 2)*X ^ 2=
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po/\
   2*Pe.natDegree<=max (XB.coeff 0).natDegree ((XB.coeff 2).natDegree+2)/\
   2*Po.natDegree<=(XB.coeff 1).natDegree/\
   upY 2 (2*k+2) Pe/\
   upY 2 (2*k+1) Po/\
   upY 2 (4*k+4) (Pe ^ 2+X*Po ^ 2):=by
 intro XB
 let binomWt (e:UK wY Mg 2) (a' b':ℕ):F:=
  WZ e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
   ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
 let A0 (a' b':ℕ):F:=∑ e:UK wY Mg 2,
  if e.1.1=0/\e.1.2.1=0 then binomWt e a' b'
  else if e.1.1=0/\e.1.2.1=1 then y0*binomWt e a' b' else 0
 let A1 (a' b':ℕ):F:=∑ e:UK wY Mg 2,
  if e.1.1=1/\e.1.2.1=0 then binomWt e a' b'
  else if e.1.1=0/\e.1.2.1=1 then x0*binomWt e a' b'
  else if e.1.1=1/\e.1.2.1=1 then y0*binomWt e a' b' else 0
 let A2 (a' b':ℕ):F:=∑ e:UK wY Mg 2,
  if e.1.1=2/\e.1.2.1=0 then binomWt e a' b'
  else if e.1.1=1/\e.1.2.1=1 then x0*binomWt e a' b' else 0
 let C0 (a' b':ℕ):F:=∑ e:UK wY Mg 2,
  if e.1.1=0/\e.1.2.1=1 then binomWt e a' b' else 0
 let C1 (a' b':ℕ):F:=∑ e:UK wY Mg 2,
  if e.1.1=1/\e.1.2.1=1 then binomWt e a' b' else 0
 have C9g:∀ idx:AAY k 2,
   (∑ e:UK wY Mg 2,WZ e*ugP k 2 x0 y0 e.1 idx)=0:=by
  apply u4l k 2
  have CRv:AHM ((∑ e:UK wY Mg 2,YS (WZ e)*udF x0 y0 e.1) -
    ∑ idx:AAY k 2,YS (∑ e:UK wY Mg 2,WZ e*ugP k 2 x0 y0 e.1 idx)*
     udE idx.1) k:=by
   have Ahi:(∑ e:UK wY Mg 2,YS (WZ e)*udF x0 y0 e.1) -
     ∑ idx:AAY k 2,YS (∑ e:UK wY Mg 2,WZ e*ugP k 2 x0 y0 e.1 idx)*
      udE idx.1=
     ∑ e:UK wY Mg 2,YS (WZ e)*
      (udF x0 y0 e.1 -
       ∑ idx:AAY k 2,YS (ugP k 2 x0 y0 e.1 idx)*udE idx.1):=by
    simp_rw[YS,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<-Finset.sum_sub_distrib (G:=AHu F)]
    apply Finset.sum_congr rfl;intro e _
    have hms:∀ x y z:AHu F,x*(y-z)=x*y-x*z:=fun x y z=>
     eq_sub_of_add_eq (G:=AHu F) (by rw[<-mul_add,sub_add_cancel (G:=AHu F)])
    rw[hms];refine congrArg₂ (· -·) rfl ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[Ahi]
   have GWo:∀ (S:Finset (UK wY Mg 2)) (g:UK wY Mg 2 ->AHu F),
     (∀ e∈S,AHM (g e) k) ->AHM (∑ e∈S,g e) k:=by
    intro S g hg;classical
    induction S using Finset.induction_on with
    | empty=>simp[u3K]
    | insert a S ha ih=>
      rw[Finset.sum_insert ha]
      exact uwI (hg a (Finset.mem_insert_self _ _)) (ih fun y hy=>hg y (Finset.mem_insert_of_mem hy))
   apply GWo;intro e _
   have AEr:=(uew wY Mg 2 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I k 2 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
  have AZ0:=uxQ Amv CRv
  rwa [sub_sub_cancel (G:=AHu F)] at AZ0
 have K2:∀ (q j a' b':ℕ) (idx:AAY k 2),j<2 ->
   ufB k 2 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj
  cases a' with
  | zero=>rfl
  | succ a''=>
    unfold ufB
    by_cases hlt:q+(a''+1)+b'<k
    .simp[show ¬ (q+(a''+1)+b'>=k) by omega,hj]
    .rw[if_pos (by omega)]
     have UA:idx.1≠(q,j,a''+1,b'):=by
      rcases idx with ⟨⟨q',j',a0,b0⟩,CEo⟩
      intro heq
      have h2:=((ujg k 2 q' j' a0 b0).mp CEo).2.1
      simp only[Prod.mk.injEq] at heq
      rcases heq with ⟨rfl,rfl,rfl,rfl⟩
      omega
     simp[UA]
 have K5:∀ (a' b':ℕ) (idx:AAY k 2),
   ufB k 2 0 2 a' b' idx=
    match a' with
    | 0=>if idx.1=(0,2,0,b') then 1 else 0
    | a''+1=>
      if a''+1+b'<k then
       (if idx.1=(0,0,a'',b'+1) then 1 else 0)+
       (if idx.1=(2,0,a'',b') then 1 else 0)
      else 0:=by
  intro a' b' idx
  cases a' with
  | zero=>rfl
  | succ a''=>
    unfold ufB
    dsimp only
    by_cases hlt:a''+1+b'<k
    .rw[if_neg (by omega),if_neg (by omega),K2 0 0 a'' (b'+1) idx (by decide),
      K2 2 0 a'' b' idx (by decide),if_pos hlt]
    .rw[if_pos (by omega),if_neg hlt]
 have EqR:∀ a0 b0,a0+b0<k ->A1 a0 b0=0:=by
  intro a0 b0 hlt
  let idx:AAY k 2:=⟨(0,1,a0,b0),
   (ujg k 2 0 1 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<-C9g idx];dsimp[A1,binomWt];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases K7 hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp only[zero_ne_one,false_and,↓reduceIte,K2 0 0 _ _ idx (by decide),idx,
    Prod.mk.injEq,one_ne_zero,and_false,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  .simp only[true_and,↓reduceIte,K2 0 1 _ _ idx (by decide),idx,Prod.mk.injEq]
   have h1:=K4 x0 y0 a1 b1 a0 b0 (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at h1 ⊢
   rw[h1];ring
  .simp only[show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[K5];cases a'<;>simp[idx]
  .simp only[zero_ne_one,false_and,true_and,↓reduceIte,
    K2 0 0 _ _ idx (by decide),K2 0 1 _ _ idx (by decide),K2 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,one_ne_zero,Nat.cast_zero,mul_zero,zero_add,add_zero,Nat.cast_ite,Nat.cast_one]
   have h1:=K4 x0 y0 a1 b1 a0 b0 x0
   have Ahi:∀ a' b',x0*(if a0=a'/\b0=b' then (1:F) else 0)=
     if a0=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[Ahi];rw[h1];ring
  .simp only[one_ne_zero,and_false,false_and,true_and,↓reduceIte]
   have h0:∀ a' b',ufB k 2 0 2 a' b' idx=0:=fun a' b'=>by
    rw[K5];cases a'<;>simp[idx]
   simp_rw[K2 0 1 _ _ idx (by decide),h0,K2 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,true_and,zero_ne_one,false_and,↓reduceIte,
    Nat.cast_zero,mul_zero,add_zero,Nat.cast_ite,Nat.cast_one]
   have h1:=K4 x0 y0 a1 b1 a0 b0 y0
   have Ahi:∀ a' b',y0*(if a0=a'/\b0=b' then (1:F) else 0)=
     if a0=a'/\b0=b' then y0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[Ahi];rw[h1];ring
 have GU1:∀ a0 b0,a0+b0+1<k ->C0 a0 b0=0:=by
  intro a0 b0 hlt
  let idx:AAY k 2:=⟨(1,0,a0,b0),
   (ujg k 2 1 0 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<-C9g idx];dsimp[C0,binomWt];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases K7 hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[K2 0 0 _ _ idx (by decide),idx]
  .simp[K2 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[K5];cases a'<;>simp[idx]
  .simp only[true_and,↓reduceIte,
    K2 0 0 _ _ idx (by decide),K2 0 1 _ _ idx (by decide),K2 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,zero_add,Nat.cast_ite,Nat.cast_one]
   have h1:=K4 x0 y0 a1 b1 a0 b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
  .simp only[one_ne_zero,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   have h0:ufB k 2 0 2 a' b' idx=0:=by rw[K5];cases a'<;>simp[idx]
   rw[K2 0 1 _ _ idx (by decide),h0,K2 1 1 _ _ idx (by decide)];simp[idx]
 have Md:∀ a0 b0,a0+b0+1<k ->C1 a0 b0=0:=by
  intro a0 b0 hlt
  let idx:AAY k 2:=⟨(1,1,a0,b0),
   (ujg k 2 1 1 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<-C9g idx];dsimp[C1,binomWt];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases K7 hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[K2 0 0 _ _ idx (by decide),idx]
  .simp[K2 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠1 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[K5];cases a'<;>simp[idx]
  .simp[K2 0 0 _ _ idx (by decide),K2 0 1 _ _ idx (by decide),K2 1 0 _ _ idx (by decide),idx]
  .simp only[true_and,↓reduceIte]
   have h0:∀ a' b',ufB k 2 0 2 a' b' idx=0:=fun a' b'=>by
    rw[K5];cases a'<;>simp[idx]
   simp_rw[K2 0 1 _ _ idx (by decide),h0,K2 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,one_ne_zero,false_and,true_and,↓reduceIte,
    Nat.cast_zero,mul_zero,zero_add,Nat.cast_ite,Nat.cast_one]
   have h1:=K4 x0 y0 a1 b1 a0 b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
 have LP:∀ b0,b0<k ->A2 0 b0=0:=by
  intro b0 hlt
  let idx:AAY k 2:=⟨(0,2,0,b0),
   (ujg k 2 0 2 0 b0).mpr ⟨by decide,by omega,Or.inr rfl⟩⟩
  rw[<-C9g idx];dsimp[A2,binomWt];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases K7 hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[K2 0 0 _ _ idx (by decide),idx]
  .simp[K2 0 1 _ _ idx (by decide),idx]
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F)=
     if 0=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[K5];cases a' with
    | zero=>simp[idx]
    | succ a''=>
      simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,
       Nat.zero_ne_add_one,false_and,and_false,↓reduceIte,Nat.cast_zero]
      split_ifs<;>simp
   simp_rw[h2];have h1:=K4 x0 y0 a1 b1 0 b0 (1:F)
   simp only[one_mul] at h1;rw[h1];simp only[Nat.choose_zero_right,Nat.sub_zero,<-pow_mul,mul_comm 2 _];ring
  .simp[K2 0 0 _ _ idx (by decide),K2 0 1 _ _ idx (by decide),K2 1 0 _ _ idx (by decide),idx]
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F)=
     if 0=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[K5];cases a' with
    | zero=>simp[idx]
    | succ a''=>
      simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,
       Nat.zero_ne_add_one,false_and,and_false,↓reduceIte,Nat.cast_zero]
      split_ifs<;>simp
   simp_rw[K2 0 1 _ _ idx (by decide),h2,K2 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,
    Nat.cast_zero,mul_zero,zero_add,add_zero]
   have Ahi:∀ a' b',x0*(if 0=a'/\b0=b' then (1:F) else 0)=
     if 0=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[Ahi];rw[K4 x0 y0 a1 b1 0 b0 x0];simp only[Nat.choose_zero_right,Nat.sub_zero,<-pow_mul,mul_comm 2 _];ring
 have MN:∀ a0 b0,a0+b0+2<k ->A2 (a0+1) b0=0:=by
  intro a0 b0 hlt
  let idx:AAY k 2:=⟨(2,0,a0,b0),
   (ujg k 2 2 0 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<-C9g idx];dsimp[A2,binomWt];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases K7 hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[K2 0 0 _ _ idx (by decide),idx]
  .simp[K2 0 1 _ _ idx (by decide),idx]
  .simp only[true_and,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F)=
     if a0+1=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[K5];cases a' with
    | zero=>simp[idx]
    | succ a''=>
      simp only[idx,Prod.mk.injEq,show (2:ℕ)≠0 by decide,false_and,↓reduceIte,zero_add,
       Nat.add_right_cancel_iff]
      by_cases heq:a0=a''/\b0=b'
      .rcases heq with ⟨rfl,rfl⟩;simp only[show a0+1+b0<k by omega,↓reduceIte,and_self,Nat.cast_one]
      .simp only[heq,and_false,false_and,true_and,↓reduceIte,ite_self,Nat.cast_zero]
   simp_rw[h2];have h1:=K4 x0 y0 a1 b1 (a0+1) b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
  .simp[K2 0 0 _ _ idx (by decide),K2 0 1 _ _ idx (by decide),K2 1 0 _ _ idx (by decide),idx]
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F)=
     if a0+1=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[K5];cases a' with
    | zero=>simp[idx]
    | succ a''=>
      simp only[idx,Prod.mk.injEq,show (2:ℕ)≠0 by decide,false_and,↓reduceIte,zero_add,
       Nat.add_right_cancel_iff]
      by_cases heq:a0=a''/\b0=b'
      .rcases heq with ⟨rfl,rfl⟩;simp only[show a0+1+b0<k by omega,↓reduceIte,and_self,Nat.cast_one]
      .simp only[heq,and_false,false_and,true_and,↓reduceIte,ite_self,Nat.cast_zero]
   simp_rw[K2 0 1 _ _ idx (by decide),h2,K2 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,
    false_and,and_false,↓reduceIte,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have Ahi:∀ a' b',x0*(if a0+1=a'/\b0=b' then (1:F) else 0)=
     if a0+1=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[Ahi];rw[K4 x0 y0 a1 b1 (a0+1) b0 x0];ring
 have LL:∀ a0,a0<k ->A0 a0 0=0:=by
  intro a0 hlt
  let idx:AAY k 2:=⟨(0,0,a0,0),
   (ujg k 2 0 0 a0 0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<-C9g idx];dsimp[A0,binomWt];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases K7 hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,↓reduceIte,
    K2 0 0 _ _ idx (by decide),idx,Prod.mk.injEq,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   have h1:=K4 x0 y0 a1 b1 a0 0 (1:F);simp only[one_mul] at h1;rw[h1]
   simp only[Nat.choose_zero_right,Nat.sub_zero,<-pow_mul,mul_comm 2 _];ring
  .simp[K2 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[K5];cases a' with
   | zero=>simp[idx]
   | succ a''=>
     simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,Nat.zero_ne_add_one,
      false_and,and_false,↓reduceIte,Nat.cast_zero]
     split_ifs<;>simp
  .simp only[true_and,zero_ne_one,one_ne_zero,and_false,false_and,↓reduceIte,
    K2 0 0 _ _ idx (by decide),K2 0 1 _ _ idx (by decide),K2 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,add_zero,Nat.cast_ite,Nat.cast_one]
   have Ahi:∀ a' b',y0*(if a0=a'/\0=b' then (1:F) else 0)=
     if a0=a'/\0=b' then y0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[Ahi];rw[K4 x0 y0 a1 b1 a0 0 y0]
   simp only[Nat.choose_zero_right,Nat.sub_zero,<-pow_mul,mul_comm 2 _];ring
  .simp only[one_ne_zero,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   have h2:ufB k 2 0 2 a' b' idx=0:=by
    rw[K5];cases a' with
    | zero=>simp[idx]
    | succ a''=>
      simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,Nat.zero_ne_add_one,
       false_and,and_false,↓reduceIte]
      split_ifs<;>simp
   rw[K2 0 1 _ _ idx (by decide),h2,K2 1 1 _ _ idx (by decide)];simp[idx]
 have LI:∀ a0 b0,a0+b0+1<k ->A0 a0 (b0+1)+A2 (a0+1) b0=0:=by
  intro a0 b0 hlt
  let idx:AAY k 2:=⟨(0,0,a0,b0+1),
   (ujg k 2 0 0 a0 (b0+1)).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<-C9g idx];dsimp[A0,A2,binomWt];rw[<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F)=
    if a0+1=a'/\b0=b' then 1 else 0:=fun a' b'=>by
   rw[K5];cases a' with
   | zero=>simp[idx]
   | succ a''=>
     simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,false_and,↓reduceIte,add_zero,
      Nat.add_right_cancel_iff]
     by_cases heq:a0=a''/\b0=b'
     .rcases heq with ⟨rfl,rfl⟩;simp only[show a0+1+b0<k by omega,↓reduceIte,and_self,Nat.cast_one]
     .simp only[heq,and_false,false_and,true_and,↓reduceIte,ite_self,Nat.cast_zero]
  rcases K7 hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp only[true_and,show (0:ℕ)≠2 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,add_zero,
    K2 0 0 _ _ idx (by decide),idx,Prod.mk.injEq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   have h1:=K4 x0 y0 a1 b1 a0 (b0+1) (1:F);simp only[one_mul] at h1;rw[h1];ring
  .simp[K2 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,false_and,true_and,↓reduceIte,zero_add]
   simp_rw[h2];have h1:=K4 x0 y0 a1 b1 (a0+1) b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
  .simp only[true_and,show (0:ℕ)≠2 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,add_zero,
    K2 0 0 _ _ idx (by decide),K2 0 1 _ _ idx (by decide),K2 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,Nat.cast_ite,Nat.cast_one]
   have Ahi:∀ a' b',y0*(if a0=a'/\b0+1=b' then (1:F) else 0)=
     if a0=a'/\b0+1=b' then y0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[Ahi];rw[K4 x0 y0 a1 b1 a0 (b0+1) y0];ring
  .simp only[one_ne_zero,zero_ne_one,show (1:ℕ)≠2 by decide,false_and,and_false,true_and,↓reduceIte,zero_add]
   simp_rw[K2 0 1 _ _ idx (by decide),h2,K2 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have Ahi:∀ a' b',x0*(if a0+1=a'/\b0=b' then (1:F) else 0)=
     if a0+1=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[Ahi];rw[K4 x0 y0 a1 b1 (a0+1) b0 x0];ring
 have GUw:∀ a0 b0,a0+b0+1<k ->A0 a0 b0=0:=by
  intro a0 b0 hlt
  cases b0 with
  | zero=>exact LL a0 (by omega)
  | succ b0'=>
    have ACa:=LI a0 b0' (by omega)
    have hA2:=MN a0 b0' (by omega)
    rw[hA2,add_zero] at ACa;exact ACa
 have DD8:∀ i j,((VZ x0 y0 (XB.coeff 0)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2) else 0:=by
  intro i j
  have hf0:XB.coeff 0=∑ e:UK wY Mg 2,
    if e.1.1=0/\e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (WZ e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
   rcases K7 hm.1 hm.2.1 with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     L8 (WZ ⟨(0,0,b1,a1),he⟩) a1 b1,
     coeff_C,if_pos rfl]
   .simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:Wa F),p*(X*q*r)=X*(p*q*r) by intro p q r;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
   .simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,mul_one,sq,
     show ∀ (p q r:Wa F),p*(X*X*q*r)=X*(p*X*q*r) by intro p q r;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
   .simp only[zero_ne_one,one_ne_zero,and_false,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     L9 (WZ ⟨(0,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
   .simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_one,
     show ∀ (p q r s:Wa F),p*(X*q*r*s)=X*(p*q*r*s) by intro p q r s;simp only [mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
  rw[hf0,F9s,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2) else 0)=
    ∑ e:UK wY Mg 2,
     if e.1.1=0/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then binomWt e (i/2) (j/2) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then y0*binomWt e (i/2) (j/2)
       else if i % 2=0/\j % 2=1 then binomWt e (i/2) (j/2) else 0)
     else 0:=by
   dsimp[A0,C0];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  have hm:=(uew wY Mg 2 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases (show (e.1.1=0/\e.1.2.1=0)\/(e.1.1=1/\e.1.2.1=0)\/(e.1.1=2/\e.1.2.1=0)\/(e.1.1=0/\e.1.2.1=1)\/(e.1.1=1/\e.1.2.1=1) by omega) with
   ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  .simp only[h1,h2,true_and,↓reduceIte]
   simpa [binomWt] using uxI x0 y0 (WZ e) e.1.2.2.2 e.1.2.2.1 i j
  .simp only[h1,h2,one_ne_zero,zero_ne_one,false_and,and_false,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,show (2:ℕ)≠0 by decide,false_and,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,one_ne_zero,zero_ne_one,and_false,true_and,↓reduceIte]
   rw[M9];dsimp[binomWt];split_ifs<;>ring
  .simp only[h1,h2,one_ne_zero,false_and,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 have DZh:∀ i j,((VZ x0 y0 (XB.coeff 1)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then C1 (i/2) (j/2) else 0:=by
  intro i j
  have hf1:XB.coeff 1=∑ e:UK wY Mg 2,
    if e.1.1=1/\e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (WZ e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1/\e.1.2.1=1 then C (C (WZ e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
   rcases K7 hm.1 hm.2.1 with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   .simp only[zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     L8 (WZ ⟨(0,0,b1,a1),he⟩) a1 b1,
     coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     Lo (WZ ⟨(1,0,b1,a1),he⟩) a1 b1,
     coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,mul_one,sq,
     show ∀ (p q r:Wa F),p*(X*X*q*r)=X*(X*(p*q*r)) by intro p q r;simp only [mul_assoc,mul_left_comm p X],
     coeff_X_mul,coeff_X_mul_zero]
   .simp only[zero_ne_one,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     L9 (WZ ⟨(0,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[one_ne_zero,and_false,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_one,
     Mc (WZ ⟨(1,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_X_mul,coeff_C,if_pos rfl,coeff_X_mul,coeff_X_mul_zero,add_zero]
  rw[hf1,F9s,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C1 (i/2) (j/2) else 0)=
    ∑ e:UK wY Mg 2,
     if e.1.1=1/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then binomWt e (i/2) (j/2) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then x0*binomWt e (i/2) (j/2)
       else if i % 2=1/\j % 2=0 then binomWt e (i/2) (j/2) else 0)
     else if e.1.1=1/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then y0*binomWt e (i/2) (j/2)
       else if i % 2=0/\j % 2=1 then binomWt e (i/2) (j/2) else 0)
     else 0:=by
   dsimp[A1,C0,C1];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  have hm:=(uew wY Mg 2 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases (show (e.1.1=0/\e.1.2.1=0)\/(e.1.1=1/\e.1.2.1=0)\/(e.1.1=2/\e.1.2.1=0)\/(e.1.1=0/\e.1.2.1=1)\/(e.1.1=1/\e.1.2.1=1) by omega) with
   ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  .simp only[h1,h2,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,true_and,↓reduceIte]
   simpa [binomWt] using uxI x0 y0 (WZ e) e.1.2.2.2 e.1.2.2.1 i j
  .simp only[h1,h2,show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,zero_ne_one,one_ne_zero,false_and,true_and,↓reduceIte]
   rw[IC3];dsimp[binomWt];split_ifs<;>ring
  .simp only[h1,h2,one_ne_zero,zero_ne_one,and_false,false_and,true_and,↓reduceIte]
   rw[M9];dsimp[binomWt];split_ifs<;>ring
 have K8:∀ i j,((VZ x0 y0 (XB.coeff 2)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then A2 (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then C1 (i/2) (j/2) else 0:=by
  intro i j
  have hf2:XB.coeff 2=∑ e:UK wY Mg 2,
    if e.1.1=2/\e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1/\e.1.2.1=1 then C (C (WZ e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
   rcases K7 hm.1 hm.2.1 with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   .simp only[show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     L8 (WZ ⟨(0,0,b1,a1),he⟩) a1 b1,
     coeff_C,if_neg (by omega)]
   .simp only[show (1:ℕ)≠2 by decide,zero_ne_one,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     Lo (WZ ⟨(1,0,b1,a1),he⟩) a1 b1,
     coeff_X_mul,coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,mul_one,sq,
     N9 (WZ ⟨(2,0,b1,a1),he⟩) a1 b1,
     coeff_X_mul,coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     L9 (WZ ⟨(0,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_X_mul,coeff_C,if_neg one_ne_zero]
   .simp only[show (1:ℕ)≠2 by decide,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_one,
     Mc (WZ ⟨(1,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_X_mul,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_X_mul,coeff_C,if_pos rfl]
  rw[hf2,F9s,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then A2 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C1 (i/2) (j/2) else 0)=
    ∑ e:UK wY Mg 2,
     if e.1.1=2/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then binomWt e (i/2) (j/2) else 0)
     else if e.1.1=1/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then x0*binomWt e (i/2) (j/2)
       else if i % 2=1/\j % 2=0 then binomWt e (i/2) (j/2) else 0)
     else 0:=by
   dsimp[A2,C1];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  have hm:=(uew wY Mg 2 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases (show (e.1.1=0/\e.1.2.1=0)\/(e.1.1=1/\e.1.2.1=0)\/(e.1.1=2/\e.1.2.1=0)\/(e.1.1=0/\e.1.2.1=1)\/(e.1.1=1/\e.1.2.1=1) by omega) with
   ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  .simp only[h1,h2,show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,show (1:ℕ)≠2 by decide,zero_ne_one,false_and,and_false,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,true_and,↓reduceIte]
   simpa [binomWt] using uxI x0 y0 (WZ e) e.1.2.2.2 e.1.2.2.1 i j
  .simp only[h1,h2,show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];simp only [VZ,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,show (1:ℕ)≠2 by decide,false_and,true_and,↓reduceIte]
   rw[IC3];dsimp[binomWt];split_ifs<;>ring
 have EzX:BR8 x0 y0 (XB.coeff 0) (2*k-2):=by
  intro i j hij;rw[DD8];split_ifs with h1 h2
  .exact GUw (i/2) (j/2) (by omega)
  .exact GU1 (i/2) (j/2) (by omega)
  .rfl
 have EeE:BR8 x0 y0 (XB.coeff 1) (2*k-1):=by
  intro i j hij;rw[DZh];split_ifs with h1 h2 h3
  .exact EqR (i/2) (j/2) (by omega)
  .exact GU1 (i/2) (j/2) (by omega)
  .exact Md (i/2) (j/2) (by omega)
  .rfl
 have P6:BR8 x0 y0 (XB.coeff 2) (2*k-2):=by
  intro i j hij;rw[K8];split_ifs with h1 h2
  .cases ha:i/2 with
   | zero=>exact LP (j/2) (by omega)
   | succ a''=>exact MN a'' (j/2) (by omega)
  .exact Md (i/2) (j/2) (by omega)
  .rfl
 have L5:∀ g:Nd F,(VZ x0 y0 g).natDegree<=g.natDegree:=by
  intro g;unfold VZ
  refine natDegree_comp_le.trans ?_
  have h1:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=g.natDegree:=natDegree_map_le
  have h2:(C (C y0)+X:Nd F).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[h1,h2]
 have L6:∀ a' b',(XB.coeff 0).natDegree/2<b' ->A0 a' b'=0:=by
  intro a' b' hb;have h0:=DD8 (2*a') (2*b');have hle:=L5 (XB.coeff 0)
  have hz:(VZ x0 y0 (XB.coeff 0)).coeff (2*b')=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have L7:∀ a' b',(XB.coeff 1).natDegree/2<b' ->A1 a' b'=0:=by
  intro a' b' hb;have h0:=DZh (2*a') (2*b');have hle:=L5 (XB.coeff 1)
  have hz:(VZ x0 y0 (XB.coeff 1)).coeff (2*b')=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have LR:∀ a' b',(XB.coeff 2).natDegree/2<b' ->A2 a' b'=0:=by
  intro a' b' hb;have h0:=K8 (2*a') (2*b');have hle:=L5 (XB.coeff 2)
  have hz:(VZ x0 y0 (XB.coeff 2)).coeff (2*b')=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have Kj:∀ a' b',Mg/2<a' ->A0 a' b'=0/\A1 a' b'=0/\A2 a' b'=0:=by
  intro a' b' ha
  have hbw:∀ e:UK wY Mg 2,binomWt e a' b'=0:=fun ⟨⟨k1,r1,b1,a1⟩,he⟩=>by
   have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he
   have ha1:a1<a':=by omega
   dsimp[binomWt];simp[Nat.choose_eq_zero_of_lt ha1]
  exact ⟨Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[hbw e],
   Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[hbw e],
   Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[hbw e]⟩
 obtain ⟨Pe,Po,h1,h2,h3,h4,h5,h6⟩:=P7 XB k Mg x0 y0 A0 A1 A2 C0 C1
  DD8 DZh K8 L6 L7 LR Kj LL LP LI EqR
 exact ⟨EzX,EeE,P6,Pe,Po,h1,h2,h3,h4,h5,h6⟩
end KerDLocalDecomp
end ukp
end ProximityPrize.SubmissionBinaryLower
