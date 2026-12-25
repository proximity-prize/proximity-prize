import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Pure65
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant
open B6407ExteriorNative B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly
open scoped Classical BigOperators
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
local notation "δ" => rationalDerivative
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (h:p≠0):planeMap p≠0:=fun z=>h
 ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem point (x:L) {A V J H M Q c:G}
 (an:A≠0) (vn:V≠0) (jn:J≠0) (hn:H≠0) (mn:M≠0) (qn:Q≠0) (cn:c≠0)
 (co:ord x c=0) (qo:0≤ord x Q) (ho:0≤ord x H) (he:ord x H%2=0)
 (mo:ord x M=0∨ord x M=1)
 (form:c*A=c*V^4+M*J^2) (line:J=Q*V+M*H) (der:A*δ V=V*J^2):
 ord x A≤3*ord x M+4*ord x H:=by
 have dn:δ V≠0:=right_ne_zero_of_mul (show A*δ V≠0 by rw[der];exact mul_ne_zero vn (pow_ne_zero _ jn))
 have eq:=congrArg (ord x) der
 rw[ord_mul _ an dn,ord_mul _ vn (pow_ne_zero 2 jn),ord_pow _ jn] at eq
 have dl:=rational_derivative_lower_order x vn dn
 have a:=mul_ne_zero cn (pow_ne_zero 4 vn)
 have b:=mul_ne_zero mn (pow_ne_zero 2 jn)
 have l:ord x (c*V^4)=4*ord x V:=by rw[ord_mul _ cn (pow_ne_zero 4 vn),co,zero_add,ord_pow _ vn];rfl
 have r:ord x (M*J^2)=ord x M+2*ord x J:=by rw[ord_mul _ mn (pow_ne_zero 2 jn),ord_pow _ jn];rfl
 have lt:4*ord x V<ord x M+2*ord x J → ord x A=4*ord x V:=by
  intro h
  have y:=(ord_add_of_lt x a b (by rw[l,r];exact h)).2
  rw[←form,ord_mul _ cn an,co,zero_add,l] at y
  exact y
 have gt:ord x M+2*ord x J<4*ord x V → ord x A=ord x M+2*ord x J:=by
  intro h
  have y:=(ord_add_of_lt x b a (by rw[l,r];exact h)).2
  rw[add_comm,←form,ord_mul _ cn an,co,zero_add,r] at y
  exact y
 have big:ord x M+ord x H<ord x V→ ord x J=ord x M+ord x H:=by
  intro h
  have y:=(ord_add_of_lt x (mul_ne_zero mn hn) (mul_ne_zero qn vn) (by
   rw[ord_mul _ mn hn,ord_mul _ qn vn];omega)).2
  rw[add_comm,←line,ord_mul _ mn hn] at y
  exact y
 have odd:ord x V%2=1→ ord x (δ V)=ord x V-1:=fun h=>(rational_derivative_odd_order x vn h).2
 norm_num only [Nat.cast_ofNat] at eq
 clear * - odd eq lt gt big dl mo ho he
 by_cases h:ord x M+ord x H<ord x V
 ·have :=big h;omega
 by_cases k:4*ord x V<ord x M+2*ord x J
 ·have :=lt k;omega
 omega

private theorem hit {D:KerD45Data} (full:∀ i,i∈D.Az↔D.P.eval (BinaryIRSProfile.domain i)=D.y i)
 (i:I) (ki:D.k i=2) (ne:i∉nativeExceptionalTwoSites D) (miss:i∉D.Az):
 ((D.gj 2)^3*D.f1.eval D.P).eval (BinaryIRSProfile.domain i)≠0:=by
 let x:=BinaryIRSProfile.domain i
 have lead:(D.gj 2).eval x≠0:=fun h=>ne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
 have b:(D.gj 1).eval x=0:=native_middle_root_of_high_site i (by omega)
 have sy:(D.f1.eval (C (D.y i))).eval x=0:=by
  apply eval_eq_zero_of_dvd_of_eval_eq_zero (native_shifted_slope_contact i)
  simp[x,ki]
 rw[eval_mul,eval_pow]
 refine mul_ne_zero (pow_ne_zero _ lead) ?_
 intro z
 apply miss
 apply (full i).mpr
 change (D.f1.eval D.P).eval x=0 at z
 rw[Fourth47.fp_eq,eval_add,eval_add,eval_mul,eval_mul,eval_pow,b,zero_mul,add_zero] at z
 rw[D.f1_eq_sum,Fin.sum_univ_three] at sy
 norm_num [eval_add,eval_mul,eval_C,eval_X,b] at sy
 have eq:(D.P.eval x)^4=(D.y i)^4:=by
  apply mul_left_cancel₀ lead
  linear_combination z-sy
 have pw:(D.P.eval x-D.y i)^4=0:=by
  rw[show (4:ℕ)=2^2 by decide,sub_pow_char_pow];change (D.P.eval x)^4-(D.y i)^4=0;rw[eq,sub_self]
 exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero pw)
private theorem forms {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
 (data:NativePureSquareData S p q r) :
 let a:=planeMap (D.gj 2)
 let V:=a*(planeMap D.P+planeValue S)
 let H:=a*data.rootK
 let M:=planeMap Ndom
 let c:=planeMap (C (Ndom.coeff 1))
 let J:=planeMap q*V+M*H
 let A:=planeMap ((D.gj 2)^3*D.f1.eval D.P)
 V≠0 ∧ (∃ h:E,H=h^2) ∧ c*A=c*V^4+M*J^2 ∧ A*δ V=V*J^2 ∧
 (δ V≠0→spatialDegree (δ V)≤(D.W_F:ℤ)-4194299):=by
 intro a V H M c J A
 have an:a≠0:=nz _ D.g2_ne_zero
 have mn:M≠0:=nz _ (by intro h;have :=locator_degree;rw[h,natDegree_zero] at this;omega)
 have cn:c≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 let d:=S.p.comp (X^2)
 have dn:planeMap d≠0:=nz _ (fun h=>S.hp ((comp_X_sq_eq_zero_iff _).mp h))
 have shift:planeMap D.P+planeValue S=planeMap S.UP/planeMap d:=by
  change planeMap D.P+planeMap S.R/planeMap d=planeMap (d*D.P+S.R)/planeMap d
  rw[map_add,map_mul];field_simp
 have vn:V≠0:=by
  unfold V;rw[shift]
  exact mul_ne_zero an (div_ne_zero (nz _ (by rw[S.UP_eq];exact S.hUP_ne)) dn)
 obtain ⟨g,g4,gf⟩:=data.root_form
 have hs:H=(a*(planeMap (C g)*data.R))^2:=by
  unfold H;rw[gf,mul_pow];unfold a;ring
 have sq:H^2=c*a^4*data.R^4:=by
  rw[hs,←pow_mul,show 2*2=4 by decide,mul_pow,mul_pow,←map_pow planeMap (C g),←C_pow,g4]
  unfold c;ring
 have ab:c*(a*planeMap (D.gj 1))=M*(planeMap q)^2:=by
  have hh:=data.q_form
  unfold nativeBetaCoefficient at hh
  rw[map_mul] at hh
  change (planeMap q)^2=c*(a*planeMap (D.gj 1)/M) at hh
  rw[hh];field_simp
 have form:c*A=c*V^4+M*J^2:=by
  unfold A J V
  rw[map_mul,map_pow,Fourth47.fp_eq,map_add,map_add,map_mul,map_mul,map_pow,map_pow,data.quartic,
   add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow M H,sq,mul_pow,show (planeMap D.P+planeValue S)^4=_
    from add_pow_char_pow (planeMap D.P) (planeValue S) 2 2,add_pow_char _ _ 2]
  change c*(a^3*(a*planeMap D.P^4+planeMap (D.gj 1)*planeMap D.P^2+
   (a*planeValue S^4+planeMap (D.gj 1)*planeValue S^2+a*M^3*data.R^4)))=_
  linear_combination a^2*(planeMap D.P^2+planeValue S^2)*ab
 have af:δ A=J^2:=by
  have eq:=congrArg rationalDerivative form
  have cd:δ c=0:=by unfold c;rw[rationalDerivative_algebraMap,derivative_C,map_zero]
  have md:δ M=c:=by unfold M;rw[rationalDerivative_algebraMap,locator_structure.1]
  rw[rationalDerivative_mul,cd,zero_mul,zero_add,rationalDerivative_add,rationalDerivative_mul,
   cd,rationalDerivative_fourth,rationalDerivative_mul,md,rationalDerivative_square,zero_mul,mul_zero,
   mul_zero,add_zero,zero_add,add_zero] at eq
  exact mul_left_cancel₀ cn eq
 have prod:δ (A*V)=0:=by
  have eq:A*V=planeMap (S.UP*D.f1.eval D.P)/planeMap d*a^4:=by
   unfold V A;rw[shift,map_mul,map_mul,map_pow];unfold a;ring
  have dd:d.derivative=0:=B6407ExteriorHasse.derivative_comp_square _
  rw[eq,rationalDerivative_mul,rationalDerivative_div _ _ dn,rationalDerivative_algebraMap,
   Fourth47.up_fp,rationalDerivative_algebraMap,dd,rationalDerivative_fourth,map_zero];ring
 rw[rationalDerivative_mul,af] at prod
 refine ⟨vn,⟨_,hs⟩,form,?_,?_⟩
 ·rw[mul_comm V];exact (eq_neg_of_add_eq_zero_right prod).trans (CharTwo.neg_eq _)
 intro dv
 have dvf:δ V=planeMap (((D.gj 2)*D.P).derivative+(D.Pj 2).comp (X^2)):=by
  unfold V a
  rw[mul_add,←map_mul,rationalDerivative_add,rationalDerivative_algebraMap,
   native_plane_coefficient_derivative,map_add]
 rw[dvf,spatialDegree_algebraMap]
 have l:=natDegree_add_le ((D.gj 2)*D.P).derivative ((D.Pj 2).comp (X^2))
 rw[natDegree_comp_X_sq] at l
 have ll:=(natDegree_derivative_le ((D.gj 2)*D.P)).trans ((Nat.sub_le ..).trans natDegree_mul_le)
 have cap:=D.two_mul_natDegree_Pj_le 2
 have ca:=D.natDegree_gj_le 2
 have cp:=D.hPdeg
 have lo:=D.hWF_lo
 change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at cap
 change (D.gj 2).natDegree≤D.W_F+1-5242875 at ca
 change D.P.natDegree≤1048575 at cp
 change 5242875≤D.W_F+1 at lo
 omega
private theorem finite {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
 (data:NativePureSquareData S p q r) (qn:q≠0)
 (full:∀ i,i∈D.Az↔D.P.eval (BinaryIRSProfile.domain i)=D.y i)
 (V J:E) (vn:V≠0) (jn:J≠0)
 (hs:∃ h:E,planeMap (D.gj 2)*data.rootK=h^2)
 (form:planeMap (C (Ndom.coeff 1))*planeMap ((D.gj 2)^3*D.f1.eval D.P)=
  planeMap (C (Ndom.coeff 1))*V^4+planeMap Ndom*J^2)
 (line:J=planeMap q*V+planeMap Ndom*(planeMap (D.gj 2)*data.rootK))
 (der:planeMap ((D.gj 2)^3*D.f1.eval D.P)*δ V=V*J^2):
 spatialDegree (planeMap ((D.gj 2)^3*D.f1.eval D.P))≤
  3*((D.Az.card:ℤ)+D.n0+D.n1+D.n3+(nativeExceptionalTwoSites D).card)+
  4*spatialDegree (planeMap (D.gj 2)*data.rootK):=by
 let A:=(D.gj 2)^3*D.f1.eval D.P
 let H:=planeMap (D.gj 2)*data.rootK
 let M:=planeMap Ndom
 let c:=planeMap (C (Ndom.coeff 1))
 have an:A≠0:=mul_ne_zero (pow_ne_zero _ D.g2_ne_zero) D.f1_eval_P_ne_zero
 have hn:H≠0:=mul_ne_zero (nz _ D.g2_ne_zero) data.rootK_ne
 have mn:M≠0:=nz _ (by intro h;have :=locator_degree;rw[h,natDegree_zero] at this;omega)
 have cn:c≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 let low:=(Finset.univ:Finset I)\nativeHighSites D
 let three:=Finset.univ.filter fun i:I=>3≤D.k i
 let cover:=((D.Az∪low)∪three)∪nativeExceptionalTwoSites D
 let nodes:=cover.map nativeDomainEmbedding
 have count:nodes.card≤D.Az.card+D.n0+D.n1+D.n3+(nativeExceptionalTwoSites D).card:=by
  have lw:low.card=D.n0+D.n1:=by
   unfold low
   rw[Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    BinaryIRSProfile.card_index,nativeHighSites_card]
   have p:=D.n_sum_eq_N
   change D.n0+D.n1+D.n2+D.n3=2097152 at p
   omega
  unfold nodes cover
  rw[Finset.card_map]
  have h:=Finset.card_union_le D.Az low
  have hh:=Finset.card_union_le (D.Az∪low) three
  have lt:=Finset.card_union_le ((D.Az∪low)∪three) (nativeExceptionalTwoSites D)
  have th:three.card=D.n3:=by unfold three KerD45Data.n3;congr 1
  omega
 have one (x:L):ord x (ext (planeMap A))≤(if x∈nodes then (3:ℤ) else 0)+4*ord x (ext H):=by
  have mo:ord x (ext M)=0∨ord x (ext M)=1:=by
   by_cases site:∃ i:I,x=jK (BinaryIRSProfile.domain i)
   ·exact Or.inr (square_polar_order_locator x site)
   left
   unfold M
   rw[extended_polynomial_order,rootMultiplicity_eq_zero (map_locator_at x (fun i h=>site ⟨i,h.symm⟩)),Nat.cast_zero]
  have he:ord x (ext H)%2=0:=by
   obtain ⟨h,hh⟩:=hs
   have nn:h≠0:=fun z=>hn (by unfold H;rw[hh,z];simp)
   unfold H
   rw[hh,map_pow,ord_pow _ ((_root_.map_ne_zero ext).mpr nn),Nat.cast_ofNat];omega
  have ho:0≤ord x (ext H):=by
   have y:=data.resultant_orders x
   dsimp only at y
   unfold H M at *
   rw[map_mul,ord_mul _ ((_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero))
     ((_root_.map_ne_zero ext).mpr data.rootK_ne),extended_polynomial_order] at he ⊢
   rw[extended_polynomial_order] at mo
   omega
  have fm:=congrArg ext form
  have li:=congrArg ext line
  have de:=congrArg ext der
  simp only [map_add ext,map_mul ext,map_pow ext,←rationalDerivative_extend] at fm li de
  have u:=point x (A:=ext (planeMap A)) (V:=ext V) (J:=ext J) (H:=ext H) (M:=ext M)
   (Q:=ext (planeMap q)) (c:=ext c) ((_root_.map_ne_zero ext).mpr (nz _ an))
   ((_root_.map_ne_zero ext).mpr vn) ((_root_.map_ne_zero ext).mpr jn) ((_root_.map_ne_zero ext).mpr hn)
   ((_root_.map_ne_zero ext).mpr mn) ((_root_.map_ne_zero ext).mpr (nz _ qn)) ((_root_.map_ne_zero ext).mpr cn)
   (extended_constant_order x _) (by rw[extended_polynomial_order];positivity) ho he mo fm
   (by unfold H;rw[map_mul];exact li) de
  by_cases site:∃ i:I,x=jK (BinaryIRSProfile.domain i)
  ·obtain ⟨i,ix⟩:=site
   split_ifs with h
   ·omega
   have miss:i∉cover:=fun y=>h (Finset.mem_map.mpr ⟨i,y,ix.symm⟩)
   simp only[cover,Finset.mem_union,not_or] at miss
   obtain ⟨⟨⟨out,nl⟩,nt⟩,ne⟩:=miss
   have ki:D.k i=2:=by
    simp only[low,three,nativeHighSites,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at nl nt
    omega
   have az:=hit full i ki ne out
   rw[ix] at ho
   unfold A
   rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero az];omega
  ·have no:ord x (ext M)=0:=by
    unfold M
    rw[extended_polynomial_order,rootMultiplicity_eq_zero (map_locator_at x (fun i h=>site ⟨i,h.symm⟩)),Nat.cast_zero]
   split<;>omega
 let support (v:G):=(ratModel v).num.roots.toFinset∪(ratModel v).denom.roots.toFinset
 let sites:=support (ext (planeMap A))∪support (ext H)
 have sum (u:E) (un:u≠0) (sub:support (ext u)⊆sites):(∑ x∈sites,ord x (ext u))=spatialDegree u:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans sub) (Finset.subset_union_right.trans sub)]
  exact spatialDegree_extend jK _ un
 have total:=Finset.sum_le_sum (s:=sites) (fun x _=>one x)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,sum _ (nz _ an) Finset.subset_union_left,sum _ hn Finset.subset_union_right,
  ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at total
 have cb: (sites.filter fun x=>x∈nodes).card≤nodes.card:=Finset.card_le_card (fun _ h=>(Finset.mem_filter.mp h).2)
 change spatialDegree (planeMap A)≤3*((D.Az.card:ℤ)+D.n0+D.n1+D.n3+(nativeExceptionalTwoSites D).card)+4*spatialDegree H
 omega
private theorem balance {A V J H M Q c:E}
 (vn:V≠0) (hn:H≠0) (mn:M≠0) (qn:Q≠0) (cn:c≠0)
 (cd:spatialDegree c=0) (qd:spatialDegree Q≤160000)
 (hd: -10000≤spatialDegree H) (md:spatialDegree M=2097152)
 (ad:spatialDegree A≤4800000)
 (form:c*A=c*V^4+M*J^2) (line:J=Q*V+M*H):
 J≠0 ∧ spatialDegree J=2097152+spatialDegree H ∧
 2*spatialDegree V=3145728+spatialDegree H:=by
 have big:spatialDegree (Q*V)<spatialDegree (M*H):=by
  rw[spatialDegree_mul qn vn,spatialDegree_mul mn hn,md]
  by_contra! h
  have jn:J≠0:=by
   intro z
   rw[z,zero_pow (by decide:2≠0),mul_zero,add_zero] at form
   have y:=congrArg spatialDegree (mul_left_cancel₀ cn form)
   rw[spatialDegree_pow vn] at y
   norm_num only [Nat.cast_ofNat] at y;omega
  have j:=spatialDegree_add_le (show Q*V+M*H≠0 by rw[←line];exact jn)
  rw[←line,spatialDegree_mul qn vn,spatialDegree_mul mn hn] at j
  have dom:spatialDegree (M*J^2)<spatialDegree (c*V^4):=by
   rw[spatialDegree_mul mn (pow_ne_zero _ jn),spatialDegree_mul cn (pow_ne_zero _ vn),
    spatialDegree_pow jn,spatialDegree_pow vn]
   norm_num only[Nat.cast_ofNat];omega
  have y:=spatialDegree_add_of_lt (mul_ne_zero mn (pow_ne_zero _ jn)) (mul_ne_zero cn (pow_ne_zero _ vn)) dom
  rw[add_comm,←form] at y
  have yy:=y.2
  rw[spatialDegree_mul cn (right_ne_zero_of_mul y.1),spatialDegree_mul cn (pow_ne_zero _ vn),spatialDegree_pow vn] at yy
  norm_num only[Nat.cast_ofNat] at yy;omega
 have h:=spatialDegree_add_of_lt (mul_ne_zero qn vn) (mul_ne_zero mn hn) big
 rw[←line,spatialDegree_mul mn hn,md] at h
 obtain ⟨jn,jd⟩:=h
 refine ⟨jn,jd,?_⟩
 have f:=mul_ne_zero cn (pow_ne_zero 4 vn)
 have g:=mul_ne_zero mn (pow_ne_zero 2 jn)
 have eq:spatialDegree (c*V^4)=spatialDegree (M*J^2):=by
  rcases lt_trichotomy (spatialDegree (c*V^4)) (spatialDegree (M*J^2)) with l | l | l
  ·have y:=spatialDegree_add_of_lt f g l
   rw[←form] at y
   have yy:=y.2
   rw[spatialDegree_mul cn (right_ne_zero_of_mul y.1),spatialDegree_mul mn (pow_ne_zero _ jn),spatialDegree_pow jn] at yy
   norm_num only[Nat.cast_ofNat] at yy;omega
  ·exact l
  ·have y:=spatialDegree_add_of_lt g f l
   rw[add_comm,←form] at y
   have yy:=y.2
   rw[spatialDegree_mul cn (right_ne_zero_of_mul y.1),spatialDegree_mul cn (pow_ne_zero _ vn),spatialDegree_pow vn] at yy
   rw[spatialDegree_mul mn (pow_ne_zero _ jn),spatialDegree_mul cn (pow_ne_zero _ vn),
    spatialDegree_pow jn,spatialDegree_pow vn] at l
   norm_num only[Nat.cast_ofNat] at yy l;omega
 rw[spatialDegree_mul cn (pow_ne_zero _ vn),spatialDegree_mul mn (pow_ne_zero _ jn),
  spatialDegree_pow jn,spatialDegree_pow vn] at eq
 norm_num only[Nat.cast_ofNat] at eq;omega

private theorem infinity {A V J H Q:E}
 (an:A≠0) (vn:V≠0) (jn:J≠0) (qn:Q≠0)
 (qd:0≤spatialDegree Q ∧ spatialDegree Q≤160000)
 (dq:δ Q≠0→0≤spatialDegree (δ Q))
 (hd: -10000≤spatialDegree H ∧ spatialDegree H≤10000)
 (hs:∃ h:E,H=h^2)
 (jd:spatialDegree J=2097152+spatialDegree H)
 (vd:2*spatialDegree V=3145728+spatialDegree H)
 (dv:δ V≠0→spatialDegree (δ V)≤1312000)
 (form:planeMap (C (Ndom.coeff 1))*A=planeMap (C (Ndom.coeff 1))*V^4+planeMap Ndom*J^2)
 (line:J=Q*V+planeMap Ndom*H) (der:A*δ V=V*J^2):
 3*(3*spatialDegree V-spatialDegree A)≤2097152-spatialDegree V:=by
 let M:=planeMap Ndom
 let c:=planeMap (C (Ndom.coeff 1))
 let U:=M/V
 have mn:M≠0:=nz _ (by intro h;have :=locator_degree;rw[h,natDegree_zero] at this;omega)
 have cn:c≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have cd:spatialDegree c=0:=by unfold c;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have md:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,locator_degree];rfl
 have un:U≠0:=div_ne_zero mn vn
 have ud:spatialDegree U=2097152-spatialDegree V:=by unfold U;rw[spatialDegree_div mn vn,md]
 have dV:δ V≠0:=right_ne_zero_of_mul (show A*δ V≠0 by rw[der];exact mul_ne_zero vn (pow_ne_zero _ jn))
 have upper:=congrArg spatialDegree der
 rw[spatialDegree_mul an dV,spatialDegree_mul vn (pow_ne_zero _ jn),spatialDegree_pow jn,Nat.cast_ofNat] at upper
 specialize dv dV
 have du:A*δ U=c*V^3:=by
  have mm:δ M=c:=by unfold M;rw[rationalDerivative_algebraMap,locator_structure.1]
  change c*A=c*V^4+M*J^2 at form
  unfold U
  rw[rationalDerivative_div _ _ vn,mm]
  field_simp
  linear_combination V*form+M*der+CharTwo.two_eq_zero (R:=E)*M*V*J^2
 have dn:δ U≠0:=right_ne_zero_of_mul (show A*δ U≠0 by rw[du];exact mul_ne_zero cn (pow_ne_zero _ vn))
 have ds:=congrArg spatialDegree du
 rw[spatialDegree_mul an dn,spatialDegree_mul cn (pow_ne_zero _ vn),spatialDegree_pow vn,Nat.cast_ofNat] at ds
 by_contra! bad
 have nd:δ (Q*U)≠0 ∧ spatialDegree (δ U)≤spatialDegree (δ (Q*U)):=by
  rw[rationalDerivative_mul]
  by_cases z:δ Q=0
  ·rw[z,zero_mul,zero_add]
   exact ⟨mul_ne_zero qn dn,by rw[spatialDegree_mul qn dn];omega⟩
  have de:=dq z
  have y:=spatialDegree_add_of_lt (mul_ne_zero qn dn) (mul_ne_zero z un) (by
   rw[spatialDegree_mul qn dn,spatialDegree_mul z un];omega)
  rw[add_comm,spatialDegree_mul z un] at y
  exact ⟨y.1,by omega⟩
 obtain ⟨lo,hi,lop,cap,_,split⟩:=native_locator_power_split 2 (by decide)
 change lo.natDegree<4 at cap
 change Ndom=lo+hi^4 at split
 obtain ⟨w,hw⟩:=(frobeniusEquiv K 2).surjective (Ndom.coeff 1)
 change w^2=Ndom.coeff 1 at hw
 let g:=planeMap (C w)
 have gg:c=g^2:=by unfold g c;rw[←map_pow,←C_pow,hw]
 let T:=Q*U+H*U^2+g*(planeMap hi)^2
 have gd:δ g=0:=by unfold g;rw[rationalDerivative_algebraMap,derivative_C,map_zero]
 have dt:δ T=δ (Q*U):=by
  have dh:δ H=0:=(rational_derivative_eq_zero_iff_square _).mpr hs
  unfold T
  rw[rationalDerivative_add,rationalDerivative_add,rationalDerivative_mul H,rationalDerivative_mul g,
   dh,gd,rationalDerivative_square,rationalDerivative_square];ring
 have tn:δ T≠0:=dt.symm ▸ nd.1
 have tn':T≠0:=fun z=>tn (by rw[z,general_derivative_zero])
 have tc:=rational_derivative_spatial_degree_le T tn
 rw[dt] at tc
 have tt:T^2=c*M*A/V^4+c*planeMap lo:=by
  have ll:M=planeMap lo+(planeMap hi)^4:=by unfold M;rw[split,map_add,map_pow]
  change c*A=c*V^4+M*J^2 at form
  change J=Q*V+M*H at line
  rw[line,add_pow_char _ _ 2,mul_pow,mul_pow] at form
  unfold T U
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow g,←gg]
  field_simp
  linear_combination -M*form - c*V^4*ll - CharTwo.two_eq_zero (R:=E)*c*V^4*planeMap lo
 have sz:=spatialDegree_add_le (show c*M*A/V^4+c*planeMap lo≠0 by rw[←tt];exact pow_ne_zero _ tn')
 have ln:planeMap lo≠0:=by apply nz;intro z;rw[z,natDegree_zero] at lop;omega
 rw[←tt,spatialDegree_pow tn',spatialDegree_div (mul_ne_zero (mul_ne_zero cn mn) an) (pow_ne_zero _ vn),
  spatialDegree_mul (mul_ne_zero cn mn) an,spatialDegree_mul cn mn,spatialDegree_pow vn,spatialDegree_mul cn ln,
  spatialDegree_algebraMap lo] at sz
 norm_num only [Nat.cast_ofNat] at sz
 omega
private theorem arithmetic (k a t n m v z e:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v)
 (he:0≤e) (hz:0≤z) (ha:z≤a)
 (res:10*k-2*a≤8*t-2097176) (lower:e-n≤k)
 (fin:3*a≤10*k+9*(n+m)+4*n-27*v) (den:z≤k+2*n)
 (two:1000000*t+2137647*n+1068663*m-1070781*v-129025*z<273946*1000000)
 (bad:4000000*t+6876568*n+3373826*m-3587074*v-126458*e<4004382*262144+10000000+876560*z):
 t≤263000 ∧ a≤31000 ∧ -10000≤a+k ∧ a+k≤10000 ∧
 2*(3*(3*(3145728+a+k)-2*(3*(1483004+n+m+v+e)+4*(a+k))))>2*(1048576-a-k):=by
 repeat' apply And.intro
 all_goals linarith

theorem limit {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
 (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
 (full:∀ i,i∈D.Az↔D.P.eval (BinaryIRSProfile.domain i)=D.y i)
 (few:D.Az.card≤1483004)
 (z:ℤ) (hz:0≤z) (ha:z≤((D.gj 2).natDegree:ℤ))
 (res:10*spatialDegree data.rootK-2*((D.gj 2).natDegree:ℤ)≤8*((D.W_F:ℤ)-5242874)-2097176)
 (lower:((nativeExceptionalTwoSites D).card:ℤ)-D.n0≤spatialDegree data.rootK)
 (fin:3*((D.gj 2).natDegree:ℤ)≤10*spatialDegree data.rootK+9*((D.n0:ℤ)+D.n1)+4*D.n0-27*D.n3)
 (den:z≤spatialDegree data.rootK+2*D.n0)
 (two:1000000*((D.W_F:ℤ)-5242874)+2137647*D.n0+1068663*D.n1-1070781*D.n3-129025*z<273946*1000000):
 4004382*262144+10000000+876560*z≤4000000*((D.W_F:ℤ)-5242874)+6876568*D.n0+3373826*D.n1-3587074*D.n3-126458*(nativeExceptionalTwoSites D).card:=by
 by_contra! bad
 obtain ⟨tc,ac,hl,hh,ineq⟩:=arithmetic (spatialDegree data.rootK) (D.gj 2).natDegree
  ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 z (nativeExceptionalTwoSites D).card
  (by positivity) (by positivity) (by positivity) (by positivity) hz ha res lower fin den two bad
 let V:=planeMap (D.gj 2)*(planeMap D.P+planeValue S)
 let H:=planeMap (D.gj 2)*data.rootK
 let M:=planeMap Ndom
 let c:=planeMap (C (Ndom.coeff 1))
 let J:=planeMap q*V+M*H
 let A:=planeMap ((D.gj 2)^3*D.f1.eval D.P)
 have an:A≠0:=nz _ (mul_ne_zero (pow_ne_zero _ D.g2_ne_zero) D.f1_eval_P_ne_zero)
 have hn:H≠0:=mul_ne_zero (nz _ D.g2_ne_zero) data.rootK_ne
 have mn:M≠0:=nz _ (by intro h;have :=locator_degree;rw[h,natDegree_zero] at this;omega)
 have cn:c≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have cd:spatialDegree c=0:=by unfold c;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have md:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,locator_degree];rfl
 have hd:spatialDegree H=((D.gj 2).natDegree:ℤ)+spatialDegree data.rootK:=by
  unfold H;rw[spatialDegree_mul (nz _ D.g2_ne_zero) data.rootK_ne,spatialDegree_algebraMap]
 have lo:=D.hWF_lo
 change 5242875≤D.W_F+1 at lo
 have qd:0≤spatialDegree (planeMap q)∧spatialDegree (planeMap q)≤160000:=by
  have b:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at b
  have qdeg:=data.q_degree bn qn
  rw[spatialDegree_algebraMap]
  omega
 have ad:spatialDegree A≤4800000:=by
  have b:=D.natDegree_f1_eval_P_le
  change (D.f1.eval D.P).natDegree≤D.W_F-1048575+1 at b
  unfold A
  rw[spatialDegree_algebraMap,natDegree_mul (pow_ne_zero _ D.g2_ne_zero) D.f1_eval_P_ne_zero,natDegree_pow]
  omega
 obtain ⟨vn,hs,form,der,dv⟩:=forms data
 obtain ⟨jn,jd,vd⟩:=balance (V:=V) (J:=J) vn hn mn (nz _ qn) cn cd qd.2 (by omega) md ad form rfl
 have av:=finite data qn full V J vn jn hs form rfl der
 have dd:δ (planeMap q)≠0→0≤spatialDegree (δ (planeMap q)):=by
  intro _;rw[rationalDerivative_algebraMap,spatialDegree_algebraMap];positivity
 have small:δ V≠0→spatialDegree (δ V)≤1312000:=fun v=> (dv v).trans (by omega)
 have cap:=infinity an vn jn (nz _ qn) qd dd (by rw[hd];exact ⟨hl,hh⟩) hs jd vd small form rfl der
 change spatialDegree A≤3*((D.Az.card:ℤ)+D.n0+D.n1+D.n3+(nativeExceptionalTwoSites D).card)+4*spatialDegree H at av
 change 3*(3*spatialDegree V-spatialDegree A)≤2097152-spatialDegree V at cap
 clear * - hd vd cap av few ineq
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Pure65
