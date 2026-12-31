import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.AnglePrefix18
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! A layer with a fixed divisor.
To avoid a scalar extension, take N simultaneous input rows and compare
their first few diagonal Hasse derivatives. The extra width l in the
output is independent of N. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Divisor18
open Polynomial Finset Module
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{N l k:ℕ}{f:Φ[X]}{U Q:Submodule E Φ}
variable{V:Submodule E Φ[X]}
def diagonal(P:Fin N→Φ[X])(i:ℕ):Φ[X]:=
 ∑j,hasseDeriv i (P j)*(Polynomial.X:Φ[X])^j.val
theorem diagonal_degree(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)(i:ℕ):
  (diagonal P i).natDegree≤N+l:=by
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply(natDegree_mul_le ..).trans
 rw[natDegree_X_pow]
 have h₁:=natDegree_hasseDeriv_le (P j) i
 have h₂:=h j
 omega
theorem diagonal_mem(P:Fin N→Φ[X])(h:∀j n,(P j).coeff n∈Q)(i n:ℕ):
  (diagonal P i).coeff n∈Q:=by
 rw[diagonal,finsetSum_coeff]
 refine Q.sum_mem fun j _=> ?_
 rw[coeff_mul_X_pow']
 split
 · rw[hasseDeriv_coeff,←nsmul_eq_mul]
   exact Q.toAddSubmonoid.nsmul_mem (h _ _) _
 exact Q.zero_mem
theorem diagonal_mul(P:Fin N→Φ[X])(F:Φ[X])(i:ℕ):
  diagonal (fun j=>F*P j) i =
   ∑ij∈antidiagonal i,hasseDeriv ij.1 F*diagonal P ij.2:=by
 simp only[diagonal,hasseDeriv_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
theorem diagonal_top(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)
  (hz:diagonal P l=0)(j:Fin N):(P j).coeff l=0:=by
 have hh (i:Fin N):hasseDeriv l (P i)=C ((P i).coeff l):=by
  rw[eq_C_of_natDegree_le_zero ((natDegree_hasseDeriv_le (P i) l).trans
   (Nat.sub_eq_zero_of_le (h i)).le),hasseDeriv_coeff]
  simp
 have hz':=congrArg (fun p:Φ[X]=>p.coeff j.val) hz
 simp only[diagonal,hh,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,coeff_zero] at hz'
 simpa using hz'
theorem diagonal_injective(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)
  (hz:∀i,diagonal P i=0):∀j,P j=0:=by
 induction l with
 | zero=>
  intro j
  rw[eq_C_of_natDegree_le_zero (h j),diagonal_top P h (hz 0),map_zero]
 | succ l ih=>
  refine ih fun j=>natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro r hr
  by_cases he:r=l+1
  · subst r;exact diagonal_top P h (hz _) j
  exact coeff_eq_zero_of_natDegree_lt ((h j).trans_lt (by omega))
theorem diagonal_detect(F:Φ[X])(hf:k<F.natDegree)
  (hu:∀R:Φ[X],(∀n,R.coeff n∈U)→F∣R→R=0)
  (P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)(hd:∀j,F∣P j)
  (hz:∀i,i<l-k→ ∀n,(diagonal P i).coeff n∈U):
  ∀j,P j=0:=by
 have hf₀:F≠0:=by rintro rfl;simp at hf
 choose R hR using hd
 have hR':P=fun j=>F*R j:=funext hR
 have ha (i:ℕ):diagonal R i=0:=by
  induction i using Nat.strong_induction_on with
  | ind i ih=>
   by_cases hi:i<l-k
   · have he:diagonal P i=F*diagonal R i:=by
      rw[hR',diagonal_mul,Finset.sum_eq_single (0,i),hasseDeriv_zero']
      · intro q hq hn
        have hq':=mem_antidiagonal.mp hq
        have ht:q.2< i:=by
         by_contra! hv
         exact hn (Prod.ext (by omega) (by omega))
        rw[ih _ ht,mul_zero]
      · simp
     have hv:=hu _ (hz i hi) (by rw[he];exact dvd_mul_right F _)
     rw[he] at hv
     exact(mul_eq_zero.mp hv).resolve_left hf₀
   · unfold diagonal
     apply Finset.sum_eq_zero
     intro j _
     by_cases hj:R j=0
     · simp[hj]
     have he:=h j
     rw[hR j,natDegree_mul hf₀ hj] at he
     rw[hasseDeriv_eq_zero_of_lt_natDegree (R j) i (by omega),zero_mul]
 have hm (j:Fin N):(R j).natDegree≤l:=by
  by_cases hj:R j=0
  · simp[hj]
  have he:=h j
  rw[hR j,natDegree_mul hf₀ hj] at he
  omega
 intro j
 rw[hR j,diagonal_injective R hm ha j,mul_zero]
def entry(V:Submodule E Φ[X])(N i n:ℕ):(Fin N→V) →ₗ[E] Φ where
 toFun P:=(diagonal (fun j=>(P j).val) i).coeff n
 map_add' P R:=by
  simp only[Pi.add_apply,Submodule.coe_add,diagonal,map_add,add_mul,
   Finset.sum_add_distrib,Polynomial.coeff_add]
 map_smul' c P:=by
  simp only[Pi.smul_apply,Submodule.coe_smul_of_tower,diagonal,
   LinearMap.map_smul_of_tower,smul_mul_assoc,←Finset.smul_sum,
   Polynomial.coeff_smul,RingHom.id_apply]
def table(V:Submodule E Φ[X])(U Q:Submodule E Φ)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q)(N l k:ℕ):
  (Fin N→V) →ₗ[E] (Fin (l-k)→Fin (N+l+1)→(Q ⧸ U.comap Q.subtype)):=
 LinearMap.pi fun i=>LinearMap.pi fun n=>
  (U.comap Q.subtype).mkQ.comp ((entry V N i.val n.val).codRestrict Q
   fun P=>diagonal_mem (fun j=>(P j).val)
    (fun j=>hQ _ (P j).property) _ _)
theorem table_injective(F:Φ[X])(hf:k<F.natDegree)
  (hu:∀R:Φ[X],(∀n,R.coeff n∈U)→F∣R→R=0)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hd:∀P∈V,F∣P)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q)(N:ℕ):
  Function.Injective (table V U Q hQ N l k):=by
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro P hP
 let A:Fin N→Φ[X]:=fun j=>(P j).val
 have ht (j:Fin N):(A j).natDegree≤l:=hl _ (P j).property
 have hz (i:ℕ) (hi:i<l-k) (n:ℕ):(diagonal A i).coeff n∈U:=by
  by_cases hb:n<N+l+1
  · have hh:=congrFun (congrFun hP ⟨i,hi⟩) ⟨n,hb⟩
    exact(Submodule.Quotient.mk_eq_zero (U.comap Q.subtype)).mp hh
  rw[coeff_eq_zero_of_natDegree_lt ((diagonal_degree A ht i).trans_lt (by omega))]
  exact U.zero_mem
 funext j
 exact Subtype.ext (diagonal_detect F hf hu A ht (fun j=>hd _ (P j).property) hz j)
theorem eventual(x y l:ℕ)(h:∀N,N*x≤(N+l+1)*y):x≤y:=by
 by_contra! hf
 let N:=(l+1)*y+1
 have hh:=(Nat.mul_le_mul_left N (show y+1≤x from hf)).trans (h N)
 unfold N at hh
 nlinarith
/-- A common divisor removes at least k+1 Taylor coefficients and every
remaining coefficient can be projected to the smaller space Q/U. -/
theorem bound[Module.Finite E Q][Module.Finite E V]
  (hU:U≤Q)(F:Φ[X])(hf:k<F.natDegree)
  (hu:∀R:Φ[X],(∀n,R.coeff n∈U)→F∣R→R=0)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hd:∀P∈V,F∣P)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q):
  finrank E V≤(l-k)*(finrank E Q-finrank E U):=by
 let S:=U.comap Q.subtype
 let ι:U →ₗ[E] S:=
  (Submodule.inclusion hU).codRestrict S (fun u=>u.property)
 have hi:Function.Injective ι:=by
  intro x y h
  exact(Submodule.inclusion_injective hU) (congrArg Subtype.val h)
 have hr:finrank E (Q ⧸ S)≤finrank E Q-finrank E U:=by
  have:=S.finrank_quotient_add_finrank
  have h:=LinearMap.finrank_le_finrank_of_injective hi
  omega
 refine(eventual _ ((l-k)*finrank E (Q ⧸ S)) l ?_).trans (Nat.mul_le_mul_left _ hr)
 intro N
 have h:=LinearMap.finrank_le_finrank_of_injective (table_injective F hf hu hl hd hQ N)
 simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,smul_eq_mul] at h
 apply h.trans_eq
 change (l-k)*finrank E (Fin (N+l+1)→(Q ⧸ S))=_
 letI hz:Module.Free E (Q ⧸ S):=Module.Free.of_divisionRing E (Q ⧸ S)
 rw[Module.finrank_pi_fintype]
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 ring
end Aster71.Banner.Divisor18
end
end
section
/-! A uniform heavy factor for a linear space of polynomial rows. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Divisor18
open Polynomial Finset Module Pool UniqueFactorizationMonoid
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{p l k:ℕ}{f g h:Φ[X]}{U Q:Submodule E Φ}
variable{V:Submodule E Φ[X]}
theorem part_of_dvd(hh:h≠0)(hi:Irreducible f)(hm:f.Monic)(hd:f∣h):
  f∈parts h:=
 Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hh).mpr ⟨hi,hm,hd⟩)
theorem copies_of_dvd(hh:h≠0)(hi:Irreducible f)(hm:f.Monic)(hd:f^k∣h):
  k≤copies h f:=by
 have hr:=(dvd_iff_normalizedFactors_le_normalizedFactors
  (pow_ne_zero k hi.ne_zero) hh).mp hd
 rw[normalizedFactors_pow,normalizedFactors_irreducible hi,hm.normalize_eq_self] at hr
 simpa[copies] using Multiset.count_le_of_le f hr
theorem dvd_of_copies(hf:f∈parts h)(hk:k≤copies h f):f^k∣h:=
 (pow_dvd_pow f hk).trans ⟨rest h f,(Pool.join hf).symm⟩
theorem weighted_derivative(f:Φ[X]):
  (Polynomial.X*derivative f).natDegree≤f.natDegree ∧
  (Polynomial.X*derivative f).coeff f.natDegree=f.leadingCoeff*f.natDegree:=by
 constructor
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   rintro (_ | n) hn
   · omega
   rw[coeff_X_mul,coeff_derivative,coeff_eq_zero_of_natDegree_lt hn,zero_mul]
 · rw[←coeff_natDegree]
   generalize f.natDegree=n
   cases n with
   | zero=>simp[coeff_X_mul_zero]
   | succ n=>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
theorem derivative_degree[CharP Φ p](hg:g≠0)(hh:h≠0)
  (h₁:g.natDegree<p)(h₂:h.natDegree<p)
  (he:derivative g*h=g*derivative h):
  g.natDegree=h.natDegree:=by
 have hm:Polynomial.X*derivative g*h=g*(Polynomial.X*derivative h):=by
  rw[mul_assoc,he,mul_left_comm]
 have hz:=congrArg (fun t:Φ[X]=>t.coeff (g.natDegree+h.natDegree)) hm
 rw[coeff_mul_add_eq_of_natDegree_le (weighted_derivative g).1 le_rfl,
   coeff_mul_add_eq_of_natDegree_le le_rfl (weighted_derivative h).1,
   (weighted_derivative g).2,(weighted_derivative h).2,coeff_natDegree,coeff_natDegree] at hz
 exact CharP.natCast_injOn_Iio Φ p h₁ h₂
  (mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hg) (leadingCoeff_ne_zero.mpr hh))
   (by linear_combination hz))
theorem proportional[CharP Φ p](hg:g≠0)(hh:h≠0)
  (h₁:g.natDegree<p)(h₂:h.natDegree<p)
  (he:derivative g*h=g*derivative h):h∣g:=by
 have hd:=derivative_degree hg hh h₁ h₂ he
 let a:=g.leadingCoeff/h.leadingCoeff
 have ha:a≠0:=div_ne_zero (leadingCoeff_ne_zero.mpr hg) (leadingCoeff_ne_zero.mpr hh)
 have hn:=mul_ne_zero (C_eq_zero.not.mpr ha) hh
 have hl:(g-C a*h).degree<g.degree:=by
  apply degree_sub_lt _ hg
  · rw[leadingCoeff_mul,leadingCoeff_C]
    exact(div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hh)).symm
  rw[degree_eq_natDegree hg,degree_eq_natDegree hn,natDegree_C_mul ha,hd]
 by_cases hz:g-C a*h=0
 · exact⟨C a,(sub_eq_zero.mp hz).trans (mul_comm ..)⟩
 have hl':=natDegree_lt_natDegree hz hl
 have hq:derivative (g-C a*h)*h=(g-C a*h)*derivative h:=by
  rw[map_sub,derivative_mul,derivative_C]
  linear_combination he
 have:=derivative_degree hz hh (hl'.trans h₁) h₂ hq
 omega
def minors(h g:Φ[X]):Φ[X]:=derivative h*g-h*derivative g
def pencil(h g:Φ[X])(a:E):=h+C (algebraMap E Φ a)*g
theorem pencil_minors(h g:Φ[X])(a:E):minors (pencil h g a) g=minors h g:=by
 rw[minors,minors,pencil,map_add,derivative_mul,derivative_C]
 ring
theorem pencil_ne(hn:minors h g≠0)(a:E):pencil h g a≠0:=by
 intro hz
 apply hn
 rw[←pencil_minors h g a,hz]
 simp[minors]
theorem square_minor(F P G:Φ[X])(hf:F^2∣P):F∣minors P G:=by
 obtain⟨W,rfl⟩:=hf
 rw[minors,pow_two,derivative_mul,derivative_mul]
 exact dvd_sub
  (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (dvd_add
   (dvd_mul_left ..) (dvd_mul_right ..)) _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)) _)
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
def heavy(h:Φ[X])(k:ℕ):=(parts h).filter (fun f=>f^(k+1)∣h)
theorem pencil_share{a b:E}(hne:a≠b)(ha:f∣pencil h g a)
  (hb:f∣pencil h g b):f∣g:=by
 have hu:IsUnit (C (algebraMap E Φ (a-b))):=isUnit_C.mpr
  (isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero (algebraMap E Φ)).mpr (sub_ne_zero.mpr hne)))
 apply hu.dvd_mul_left.mp
 rw[map_sub,map_sub,sub_mul]
 simpa only[pencil,add_sub_add_left_eq_sub] using dvd_sub ha hb
theorem pencil_generic[Infinite E](hk:0<k)(hn:minors h g≠0):
  ∃a:E, ∀f∈heavy (pencil h g a) k,f^(k+1)∣g:=by
 by_contra! hx
 choose u hu hv using hx
 have hmap:Set.MapsTo u Set.univ (parts (minors h g):Set Φ[X]):=by
  intro a _
  obtain⟨ha,hb⟩:=mem_filter.mp (hu a)
  obtain⟨hi,hm,_⟩:=good (pencil_ne hn a) ha
  apply part_of_dvd hn hi hm
  rw[←pencil_minors h g a]
  exact square_minor _ _ _ ((pow_dvd_pow _ (show 2≤k+1 by omega)).trans hb)
 obtain⟨a,_,b,_,hne,he⟩:=Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmap
  (Finset.finite_toSet _)
 exact hv a (pencil_share hne (mem_filter.mp (hu a)).2 (by rw[he];exact(mem_filter.mp (hu b)).2))
theorem common[Infinite E][CharP Φ p](hk:0<k)(hp:l<p)
  (hl:∀P∈V,Polynomial.natDegree P≤l)(hv:∃P∈V,P≠0):
  ∃P∈V,P≠0∧ ∀f∈parts P,k<copies P f→ ∀G∈V,f^(k+1)∣G:=by
 have ex:∃n, ∃P∈V,P≠0∧(heavy P k).card=n:=by
  obtain⟨P,hP,hz⟩:=hv
  exact⟨_,P,hP,hz,rfl⟩
 obtain⟨P,hP,hz,hd⟩:=Nat.find_spec ex
 refine⟨P,hP,hz,?_⟩
 intro f hf hm G hG
 by_cases hg:G=0
 · rw[hg];exact dvd_zero _
 by_cases hn:minors P G=0
 · have hdiv:=proportional hg hz ((hl G hG).trans_lt hp) ((hl P hP).trans_lt hp)
    (by rw[mul_comm,mul_comm G];exact(sub_eq_zero.mp hn).symm)
   exact(dvd_of_copies hf hm).trans hdiv
 obtain⟨a,ha⟩:=pencil_generic (E:=E) hk hn
 have hsub:heavy (pencil P G a) k⊆heavy P k:=by
  intro u hu
  obtain⟨hc,hd⟩:=mem_filter.mp hu
  obtain⟨hi,hm,_⟩:=good (pencil_ne hn a) hc
  have ht:u^(k+1)∣P:=by
   have hs:=dvd_sub hd (dvd_mul_of_dvd_right (ha u hu) (C (algebraMap E Φ a)))
   simpa only[pencil,add_sub_cancel_right] using hs
  exact mem_filter.mpr ⟨part_of_dvd hz hi hm ((dvd_pow_self _ (by omega)).trans ht),ht⟩
 have hv':pencil P G a∈V:=by
  have hc:=V.smul_mem a hG
  rw[Algebra.smul_def,Polynomial.algebraMap_apply] at hc
  exact V.add_mem hP hc
 have he:=Finset.eq_of_subset_of_card_le hsub (hd.le.trans
  (Nat.find_min' ex ⟨_,hv',pencil_ne hn a,rfl⟩))
 exact ha _ (by rw[he];exact mem_filter.mpr ⟨hf,dvd_of_copies hf hm⟩)
theorem narrow[Infinite E][CharP Φ p][Module.Finite E Q][Module.Finite E V]
  (hU:U≤Q)(hk:0<k)(hp:l<p)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q)
  (he:∀P∈V,P≠0→ ∃f∈parts P,k<copies P f ∧
   ∀R:Φ[X],R≠0→(∀n,R.coeff n∈U)→f∈parts R→copies R f≤k):
  finrank E V≤(l-k)*(finrank E Q-finrank E U):=by
 by_cases hv:∃P∈V,P≠0
 · obtain⟨P,hP,hz,hc⟩:=common hk hp hl hv
   obtain⟨f,hf,hm,hu⟩:=he P hP hz
   obtain⟨hi,hmon,_⟩:=good hz hf
   have hdeg:k<(f^(k+1)).natDegree:=by
    rw[natDegree_pow]
    exact Nat.le_mul_of_pos_right _ (size_pos hz hf)
   refine bound hU _ hdeg ?_ hl (hc f hf hm) hQ
   intro R hr hd
   by_contra hn
   have hpart:=part_of_dvd hn hi hmon ((dvd_pow_self _ (by omega)).trans hd)
   exact(hu R hn hr hpart).not_gt (copies_of_dvd hn hi hmon hd)
 push Not at hv
 have hv':V=⊥ := eq_bot_iff.mpr (fun P hP=>by rw[hv P hP];exact Submodule.zero_mem _)
 subst V
 simp
end Aster71.Banner.Divisor18
end
end
section
/-! Relate the new roof to the full space and the (1,2) guard. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k l a w n m p r:ℕ}{f h:Polynomial Φ}
theorem width_lower(hn:pderiv 3 H≠0):2≤width H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 3).mp hi
 have ht:tail ν≤width H:=highest scale H _ hν
 rw[tail_eq] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem roof_full(hr:h∈roof φ l a w n):h∈Banner.roof φ l a w (w+1):=by
 obtain⟨hh,hp⟩:=mem_palette.mp hr
 refine mem_palette.mpr ⟨hh,fun i=> ?_⟩
 obtain⟨P,hP,he⟩:=hp i
 refine⟨P,Banner.tail_mem.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=strip_mem.mp (tail_mem.mp hP x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[Contact.ord_eq] at hw;omega⟩
theorem view_le(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w n:ℕ):
  tailView φ a w n≤Banner.tailView φ a w (w+1):=by
 apply Submodule.map_mono
 intro F hF
 refine Banner.tail_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[Contact.ord_eq] at hw;omega⟩
theorem last_cap(hr:h∈roof φ l a w (n+1)):
  cloud E h≤sheet φ scale scale n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 i
 have hv:WeightCap scale n P:=fun x hx=>
  Nat.le_of_lt_succ (strip_mem.mp (tail_mem.mp hP x hx)).2.2
 exact⟨P,hv,hv,he⟩
open Plane in
theorem copy_width(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hh:h≠0)(hf:f∈parts h)
  (hr:h∈roof φ l a w (n+1))(hx:Transcendental (base φ 2) (f.coeff i))
  {u:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) u):
  r*copies h f*2≤width H*n:=by
 have hc:Cut φ 2 scale (width H):=
  make_cut (by decide) (by decide) (by decide) (cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 simpa only[show scale 2*scale 3=2 by decide] using hc.width_bound hφ (ribbon_factor hφ hh hf (last_cap hr) i) (trans_block hx hi)
open Plane in
theorem guarded[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ r)(hu:width H*n<2*r*(k+1))
  (hh:h≠0)(hr:h∈roof φ l a w (n+1)):Guarded E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf (roof_full hr) i)
  (copies_pos hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have hw:=copy_width hp hφ hn hh hf hr hx hi
 rw[show r*copies h f*2=2*r*copies h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (2*r) hk).trans hw)
end Aster71.Banner.Angle18
end
end
section
/-! Rank of a (1,2) slice and its contribution after removal of a common factor. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Angle18
open Finset Module Census Biv Contact Swell.Tiers MvPolynomial Deck Gauge Pool Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b u w i j t z n k q r l p:ℕ}{f h:Polynomial Φ}
def stop(q r k:ℕ):=(2*r*(k+1)-1)/q
def drop(a w b u q r k:ℕ):=
 let n:=stop q r k
 «prefix» a w (n+1) - «prefix» (a-b) (w-u) (n+1-q)
def left(a w b u q r l k:ℕ):=
 (l-k)*(massFast a w-massFast (a-b) (w-u)-drop a w b u q r k)
theorem stop_lt(hq:0<q)(hr:0<r)(k:ℕ):q*stop q r k<2*r*(k+1):=by
 have h:=Nat.mul_div_le (2*r*(k+1)-1) q
 unfold stop
 have h0:0<2*r*(k+1):=by positivity
 omega
theorem rank_drop(hp:Banner.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree)(r k:ℕ):
  finrank E (tailView φ a w (stop (width H) r k+1)) =
    drop a w H.totalDegree (idx H) (width H) r k:=by
 have hc:=tail_rank_sum hp hh hb hu (stop (width H) r k+1)
 rw[prefix_eq hw,prefix_eq ha] at hc
 dsimp only[drop]
 omega
theorem rank_main(hp:Banner.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree):
  finrank E (Banner.tailView φ a w (w+1)) =
    massFast a w-massFast (a-H.totalDegree) (w-idx H):=by
 have hs:Banner.strip (a-H.totalDegree) (w-idx H) (w+1-Banner.width H) =
   Banner.strip (a-H.totalDegree) (w-idx H) (w-idx H+1):=by
  have hu':=Banner.width_bound H
  ext ν
  rw[Banner.strip_mem,Banner.strip_mem,Banner.tail_eq,Contact.ord_eq]
  omega
 have hc:=Banner.tail_rank_sum hp hh hb hu (w+1)
 rw[hs,Swell.strip_all hw,Swell.strip_all ha] at hc
 omega
theorem left_eq(hp:Banner.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree)(r l k:ℕ):
  (l-k)*(finrank E (Banner.tailView φ a w (w+1)) -
   finrank E (tailView φ a w (stop (width H) r k+1))) =
   left a w H.totalDegree (idx H) (width H) r l k:=by
 rw[rank_main hp hh hb hu ha hw,rank_drop hp hh hb hu ha hw,left]
open Plane in
theorem no_copy(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hh:h≠0)(hf:f∈parts h)(hr:0<r)
  (hroof:h∈roof φ l a w (stop (width H) r k+1))
  (hx:Transcendental (base φ 2) (f.coeff i))
  {v:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) v):
  copies h f≤k:=by
 have hq:=width_lower (show pderiv 3 H≠0 by intro he;exact hn (by rw[he,map_zero]))
 have hlt:=stop_lt (q:=width H) (by omega) hr k
 have hc:=copy_width hp hφ hn hh hf hroof hx hi
 by_contra! hg
 rw[show r*copies h f*2=2*r*copies h f by ring] at hc
 exact hlt.not_ge ((Nat.mul_le_mul_left (2*r) hg).trans hc)
theorem width_band(hd:H.degreeOf 3=2):
  4≤width H∧2*width H≤Banner.width H+2:=by
 have h3:∃ν∈H.support,ν 3=2:=by
  have hv:(3:Coord)∈H.vars:=mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
  obtain⟨v,hv,_⟩:=(mem_vars_iff_mem_support 3).mp hv
  obtain⟨ν,hν,he⟩:=H.support.exists_mem_eq_sup ⟨v,hv⟩ (fun x=>x 3)
  refine⟨ν,hν,?_⟩
  rw[degreeOf_eq_sup,he] at hd;exact hd
 constructor
 · obtain⟨ν,hν,he⟩:=h3
   have ht:tail ν≤width H:=highest scale H _ hν
   rw[tail_eq] at ht
   omega
 · obtain⟨v,hv,_⟩:=h3
   obtain⟨ν,hν,he⟩:=H.support.exists_mem_eq_sup ⟨v,hv⟩ (fun x=>Finsupp.weight scale x)
   have hw:width H=tail ν:=he
   have ht:Banner.tail ν≤Banner.width H:=highest Banner.scale H _ hν
   have hu:ν 3≤H.degreeOf 3:=monomial_le_degreeOf 3 hν
   rw[hw,tail_eq]
   rw[Banner.tail_eq] at ht
   omega
theorem width_range(hd:H.degreeOf 3=2)(hn:∀ν∈H.support,ν 3=2→ν 2=0):
  4≤width H∧width H≤ max 4 ((Banner.width H+1)/2):=by
 refine⟨(width_band hd).1,Finset.sup_le fun ν hν=> ?_⟩
 change tail ν≤_
 have ht:Banner.tail ν≤Banner.width H:=highest Banner.scale H _ hν
 have hu:ν 3≤H.degreeOf 3:=monomial_le_degreeOf 3 hν
 have hv:=hn ν hν
 rw[tail_eq]
 rw[Banner.tail_eq] at ht
 omega
end Aster71.Banner.Angle18
end
section
/-! Turning either a heavy-factor witness or a failure of Guarded
into a rank bound for a polynomial layer. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Divisor18
open Finset Module Census Plane Pool Gauge Deck MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a w n i p l k r:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
def Witness(φ:MvPolynomial Coord E →ₐ[E] Φ)(r k:ℕ)(h:Polynomial Φ):=
 ∃f∈parts h,k<copies h f ∧
  ∃i,Transcendental (base φ 2) (f.coeff i) ∧
   ∃v:Fin r→Φ,LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) v
theorem witness[CharP Φ p](hp:principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ r)(hh:h≠0)(hr:h∈roof φ l a w (w+1))
  (hb:¬Guarded E δ h k):Witness φ r k h:=by
 unfold Guarded at hb
 push Not at hb
 obtain⟨f,hf,he,hk,i,hi⟩:=hb
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have hx:Transcendental (base φ 2) (f.coeff i):=fun ha=>
  hi (constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i) (copies_pos hf) ht ha hz)
 exact⟨f,hf,hk,i,hx,hm _ hz hx⟩
theorem rows[CharP Φ p](hk:0<k)(hl:l<p)(hv:V≤roof φ l a w (w+1))
  (hw:∀P∈V,P≠0→ Witness φ r k P)
  {U:Submodule E Φ}(hu:U≤tailView φ a w (w+1))
  (hn:∀R:Polynomial Φ,R≠0→(∀n,R.coeff n∈U)→ ¬Witness φ r k R):
  finrank E V≤(l-k)*(finrank E (tailView φ a w (w+1))-finrank E U):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 refine narrow hu hk hl (fun _ h=>(mem_palette.mp (hv h)).1)
  (fun _ h=>(mem_palette.mp (hv h)).2) ?_
 intro P hP hz
 obtain⟨f,hf,hd,hi⟩:=hw P hP hz
 refine⟨f,hf,hd,?_⟩
 intro R hR hR' hf'
 by_contra! he
 exact hn R hR hR' ⟨f,hf',he,hi⟩
theorem angle[CharP Φ p](hk:0<k)(hl:l<p)(hr:0<r)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤Angle18.left a w H.totalDegree (idx H) (Angle18.width H) r l k:=by
 rw[←Angle18.left_eq hp hh hb hu ha hw]
 refine rows hk hl hv hwit (Angle18.view_le ..) ?_
 rintro R hR hmem ⟨f,hf,hd,i,hx,v,hi⟩
 exact hd.not_ge (Angle18.no_copy (a:=a) (w:=w) (l:=R.natDegree)
  hp hφ hn hR hf hr (mem_palette.mpr ⟨le_rfl,hmem⟩) hx hi)
theorem ordinary[CharP Φ p](hk:0<k)(hl:l<p)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hnw:n≤w)(hnr:width H*n<6*r*(k+1))
  (hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤(l-k)*(finrank E (tailView φ a w (w+1)) -
    finrank E (tailView φ a w (n+1))):=by
 refine rows hk hl hv hwit (view_mono _ _ _ (Nat.add_le_add_right hnw _)) ?_
 rintro R hR hmem ⟨f,hf,hd,i,hx,v,hi⟩
 have hr:R∈roof φ R.natDegree a w (n+1):=mem_palette.mpr ⟨le_rfl,hmem⟩
 have hc:Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hR hf (last_cap hr) i) (trans_block hx hi)
 change r*copies R f*(2*3)≤_ at hw
 rw[show r*copies R f*(2*3)=6*r*copies R f by ring] at hw
 exact hnr.not_ge ((Nat.mul_le_mul_left (6*r) hd).trans hw)
end Aster71.Banner.Divisor18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
def Within(Q:Submodule E Φ)(P:Φ[X]):Prop:= ∀j,P.coeff j∈Q
theorem Within.mult{P H:Φ[X]}(hP:Within Q P)(hH:Within S H)
  (hm:∀u∈Q,∀v∈S,u*v∈U):Within U (P*H):=by
 intro j
 rw[coeff_mul]
 exact U.sum_mem fun t _=>hm _ (hP _) _ (hH _)
def Flag(Q:Submodule E Φ)(f:Φ[X])(d:ℕ)(x:Φ):=
 ∃P:Φ[X],Within Q P∧f∣P∧P.natDegree≤d∧P.coeff d=x
theorem Flag.extend{x:Φ}(h:Flag Q f i x)(hi:i≤d):Flag Q f d x:=by
 obtain⟨P,hP,hf,hp,rfl⟩:=h
 refine⟨P*Polynomial.X^(d-i),?_,dvd_mul_of_dvd_left hf _,?_,?_⟩
 · intro n
   rw[coeff_mul_X_pow']
   split
   · exact hP _
   exact Q.zero_mem
 · exact natDegree_mul_le.trans (by rw[natDegree_X_pow];omega)
 rw[coeff_mul_X_pow',if_pos (Nat.sub_le _ _),show d-(d-i)=i by omega]
def leader(Q:Submodule E Φ)(f:Φ[X]):Submodule E Φ where
 carrier:={x | ∃d,Flag Q f d x}
 zero_mem':=⟨0,0,fun _=>by simp,dvd_zero _,by simp,by simp⟩
 add_mem':=by
  rintro x y ⟨i,hi⟩ ⟨j,hj⟩
  obtain⟨P,hP,hf,hp,rfl⟩:=hi.extend (le_max_left i j)
  obtain⟨H,hH,hg,hh,rfl⟩:=hj.extend (le_max_right i j)
  exact⟨max i j,P+H,fun k=>by rw[coeff_add];exact Q.add_mem (hP k) (hH k),
   dvd_add hf hg,natDegree_add_le_of_degree_le hp hh,coeff_add ..⟩
 smul_mem':=by
  rintro a x ⟨d,P,hP,hf,hp,rfl⟩
  refine⟨d,a•P,fun k=> ?_,?_,(natDegree_smul_le a P).trans hp,Polynomial.coeff_smul ..⟩
  · rw[Polynomial.coeff_smul];exact Q.smul_mem a (hP k)
  rw[Algebra.smul_def]
  exact dvd_mul_of_dvd_right hf _
theorem leader_le:leader Q f≤Q:=by
 rintro x ⟨d,P,hP,hf,hp,rfl⟩
 exact hP _
theorem leader_product(hm:∀u∈Q,∀v∈S,u*v∈U)
  {x y:Φ}(hx:x∈leader Q f)(hy:y∈S):x*y∈leader U f:=by
 obtain⟨d,P,hP,hf,hp,rfl⟩:=hx
 refine⟨d,P*C y,?_,dvd_mul_of_dvd_left hf _,natDegree_mul_le.trans ?_,?_⟩
 · intro n;rw[coeff_mul_C];exact hm _ (hP _) _ hy
 · simpa only[natDegree_C,add_zero] using hp
 rw[coeff_mul_C]
theorem separate(h:Disjoint (leader Q f) S)
  (P:Φ[X])(hP:∀n,P.coeff n∈S)(hQ:S≤Q)(hd:f∣P):P=0:=by
 have hh:P.coeff P.natDegree∈leader Q f:=
  ⟨P.natDegree,P,fun n=>hQ (hP n),hd,le_rfl,rfl⟩
 have he:=Submodule.disjoint_def.mp h _ hh (hP P.natDegree)
 rwa[coeff_natDegree,leadingCoeff_eq_zero] at he
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Koala73.Geometry Koala73.Loom
open Aster71.Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
abbrev face(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (a w:ℕ):=tailView φ a w (w+1)
theorem boxed(ha:H.totalDegree≤a)(hw:idx H≤w):
  φ H∈face φ a w:=by
 refine⟨H,?_,rfl⟩
 by_cases h:H=0
 · rw[h];exact Submodule.zero_mem _
 exact(tail_iff h).mpr ⟨ha,hw,Nat.lt_succ_of_le ((width_bound _).trans hw)⟩
theorem open_face{x:Φ}(hx:x∈face φ a w):
  ∃P,φ P=x∧P.totalDegree≤a∧idx P≤w:=by
 obtain⟨P,hP,hx⟩:=hx
 refine⟨P,hx,?_⟩
 by_cases h:P=0
 · rw[h];simp[idx,MvPolynomial.weightedTotalDegree]
 obtain⟨ha,hw,_⟩:=(tail_iff h).mp hP
 exact⟨ha,hw⟩
theorem face_mono(ha:a≤a')(hw:w≤w'):face φ a w≤face φ a' w':=by
 intro x hx
 obtain⟨P,rfl,hP,hQ⟩:=open_face hx
 exact boxed (hP.trans ha) (hQ.trans hw)
theorem face_mult(x:Φ)(hx:x∈face φ a w)(y:Φ)(hy:y∈face φ a' w'):
  x*y∈face φ (a+a') (w+w'):=by
 obtain⟨P,rfl,hP,hQ⟩:=open_face hx
 obtain⟨R,rfl,hR,hS⟩:=open_face hy
 rw[←map_mul]
 by_cases hp:P=0
 · simp[hp]
 by_cases hr:R=0
 · simp[hr]
 apply boxed
 · rw[MvPolynomial.totalDegree_mul_of_isDomain hp hr]
   exact Nat.add_le_add hP hR
 rw[idx,weight_mul _ hp hr]
 exact Nat.add_le_add hQ hS
theorem face_ne:face φ a w≠ ⊥ := by
 have h:φ 1∈face φ a w:=boxed (by simp) (by simp[idx,MvPolynomial.weightedTotalDegree])
 intro hh
 simpa[hh] using h
end Aster71.Banner.Brunn18
end
end
