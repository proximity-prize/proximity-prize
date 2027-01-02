-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc020
import Mathlib.Algebra.Polynomial.Homogenize
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! Exact physical heights, with the sharp lower bound supplied by a highest jet monomial. -/
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def altitude(d:ℕ)(F:MvPolynomial Coord (Polynomial k)):=
 weightedTotalDegree (weight d) (wide F)
theorem aFw:
  altitude d F≤ m↔Height d m F:=by
 rw[altitude,agS]
 constructor
 · intro h a ha
   have hp:F.coeff a≠0:=mem_support_iff.mp ha
   have hi:a.optionElim (F.coeff a).natDegree∈(wide F).support:=by
    rw[mem_support_iff,aFr,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
   simpa only[aFq] using h _ hi
 intro h a ha
 have hx:=mem_support_iff.mp ha
 conv at hx=>lhs;rw[←Finsupp.optionElim_some a,aFr]
 have hn:F.coeff a.some≠0:=by
  intro hz
  exact hx (by rw[hz,Polynomial.coeff_zero])
 have hn':=h _ (mem_support_iff.mpr hn)
 rw[←Finsupp.optionElim_some a,aFq]
 exact(Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'
theorem af6(d:ℕ)(F:MvPolynomial Coord (Polynomial k)):
  Height d (altitude d F) F:=
 aFw.mp le_rfl
theorem aFy(hF:F≠0)(hG:G≠0)(d:ℕ):
  altitude d (F*G)=altitude d F+altitude d G:=by
 unfold altitude
 rw[map_mul,aia _ (aFs hF) (aFs hG)]
theorem aFx(hd:d≤n)(F:MvPolynomial Coord (Polynomial k)):
  altitude d F≤altitude n F:=by
 apply aFw.mpr
 intro i hi
 exact(Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _).trans (af6 n F i hi)
theorem aFu(d:ℕ)(hF:F≠0):
  d*F.totalDegree≤altitude d F:=by
 obtain⟨i,hi,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
  (fun x=>x.sum fun _ a=>a)
 rw[totalDegree,he]
 have h₀:=af6 d F i hi
 exact(Nat.le_add_left _ _).trans h₀
theorem aFv(d:ℕ)(hF:F≠0)(hH:H∣F):
  altitude d H≤altitude d F:=by
 obtain⟨G,rfl⟩:=hH
 rw[aFy (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)]
 exact Nat.le_add_right ..
end aaa.Raw
end
end
section
/-! A short physical polynomial and its factors over the polynomial ring, with both jet degrees and exact physical heights. -/
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
theorem aGc(hf:F≠0)(hg:G≠0):index (F*G)=index F+index G:=by
 let L:=FractionRing (Polynomial k)
 rw[←ajo (E:=L),map_mul,idx,aia _ (ajp hf) (ajp hg)]
 exact congrArg₂ Nat.add (ajo F) (ajo G)
theorem aGb(F:MvPolynomial Coord (Polynomial k)):
  index F≤3*F.totalDegree:=by
 let L:=FractionRing (Polynomial k)
 rw[←ajo (E:=L),←ajn (E:=L) F]
 exact aCn _
theorem aFU(hr:R≠0)(h:H∣R):H.totalDegree≤R.totalDegree:=by
 obtain⟨G,rfl⟩:=h
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
 exact Nat.le_add_right ..
theorem aGa(hr:R≠0)(h:H∣R):index H≤ index R:=by
 obtain⟨G,rfl⟩:=h
 rw[aGc (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
 exact Nat.le_add_right ..
structure Seed(f:Family) (y:K→ Coord→E)
  (R:MvPolynomial Coord (Polynomial k)):Prop where
 ne:R≠0
 degree:R.totalDegree≤251
 order:index R≤109
 height:altitude 131961 R<186*178276
 afN:∀z∈f.aaR,eval (y z) (toE R)=0
 count:264940000000000000=f.aaR.card
structure Atom(R H:MvPolynomial Coord (Polynomial k)):Prop where
 prime:Prime H
 divides:H∣R
 positive:0< index H
namespace Atom
variable(h:Atom R H)
include h
theorem degree_pos:0<H.totalDegree:=by
 have:=aGb H
 have:=h.positive
 omega
theorem aHq:TypeCap (toE H) H.totalDegree (index H):=
 ⟨aER h.prime h.degree_pos,ajn _,ajo _⟩
theorem aHa(hr:Seed f y R):altitude 131961 H<186*178276:=
 (aFv _ hr.ne h.divides).trans_lt hr.height
theorem box(hr:Seed f y R):ayJ k (186*178276) (toE H):=
 aze (aFw.mp (h.aHa hr).le)
theorem degree(hr:Seed f y R):H.totalDegree≤251:=
 (aFU hr.ne h.divides).trans hr.degree
theorem bound(hr:Seed f y R):index H≤109:=
 (aGa hr.ne h.divides).trans hr.order
theorem short(hr:Seed f y R):aeU k (toE H):=
 (h.box hr).short Dp ((ajn H).le.trans (h.degree hr))
end Atom
end aaa.Raw
end
end
section
/-! Physical polynomials in ordinary jet coordinates, with an optional cap on the third exponent. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
abbrev Shape:=Coord →₀ ℕ
abbrev ahI(k:Type) [Field k]:=MvPolynomial Coord (Polynomial k)
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def ord(x:Shape):=Finsupp.weight Fin.val x
theorem ad8(x:Shape):ord x=x 1+2*x 2+3*x 3:=by
 rw[ord,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul]
 omega
theorem adW(x:Shape):x.degree=x 0+x 1+x 2+x 3:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,add_assoc]
def entries(a w l:ℕ):Finset Shape:=
 (flat.region a w).toFinset.filter (fun x=>x 3≤l)
theorem entry:x∈entries a w l↔x.degree≤a∧ord x≤w∧x 3≤l:=by
 rw[entries,mem_filter,Set.mem_toFinset]
 unfold Box.region
 rw[Set.mem_ofPred_eq,aCj.first,aCj.second,←Finsupp.degree_eq_weight_one]
 unfold ord
 tauto
def box(k:Type)[Field k](a w l:ℕ):Submodule k (ahI k):=
 (restrictSupport (Polynomial k) (↑(entries a w l):Set Shape)).restrictScalars k
theorem mem_box:F∈box k a w l↔ ∀x∈F.support,x∈entries a w l:=
 mem_restrictSupport_iff (Polynomial k)
theorem aFB{a' w' l':ℕ}(ha:a≤a')(hw:w≤w')(hl:l≤l'):
  box k a w l≤box k a' w' l':=by
 intro F hF
 refine mem_box.mpr fun x hx=> ?_
 obtain⟨hb,hi,hj⟩:=entry.mp (mem_box.mp hF x hx)
 exact entry.mpr ⟨hb.trans ha,hi.trans hw,hj.trans hl⟩
theorem aF7:F∈box k a w w↔F.totalDegree≤a∧Raw.index F≤w:=by
 rw[mem_box,totalDegree,Raw.index,weightedTotalDegree,Finset.sup_le_iff,Finset.sup_le_iff]
 constructor
 · intro h
   exact⟨fun x hx=>(entry.mp (h x hx)).1,fun x hx=>(entry.mp (h x hx)).2.1⟩
 rintro ⟨ha,hw⟩ x hx
 have hi:ord x≤w:=hw _ hx
 exact entry.mpr ⟨ha _ hx,hi,by rw[ad8] at hi;omega⟩
end aaa.adI
end
end
section
/-! Local contact in ordinary derivative coordinates. The four output variables encode V, −W/2, R/6 and the remainder. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aGn(α:k):=Polynomial.X-Polynomial.C α
def aGg(α:k):ahI k:=cc (aGn α)
theorem aGh(α:k):aGg α≠0:=
 (map_ne_zero_iff _ (C_injective _ _)).mpr (Polynomial.X_sub_C_ne_zero α)
def aGe(α:k):ahI k:=
 aGg α*xx 0+aGg α^2*xx 1+aGg α^3*xx 2+aGg α^4*xx 3
def aHr(α:k):Jet (ahI k):=
 ⟨aGg α,aGe α,xx 0,-xx 1,xx 2⟩
theorem adO(α:k):(aHr α).Hit:=by
 constructor
 · refine⟨xx 0+aGg α*xx 1+aGg α^2*xx 2+aGg α^3*xx 3,?_⟩
   simp only[aHr,aGe]
   ring
 · refine⟨xx 1+aGg α*xx 2+aGg α^2*xx 3,?_⟩
   simp only[Jet.L,aHr,aGe]
   ring
 · refine⟨xx 2+aGg α*xx 3,?_⟩
   simp only[Jet.M,Jet.L,aHr,aGe]
   ring
 · refine⟨xx 3,?_⟩
   simp only[Jet.N,Jet.M,Jet.L,aHr,aGe]
   ring
def aHn(α β:k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval ![cc (Polynomial.C β)+aGe α,xx 0,-2*xx 1,6*xx 2]
theorem aHo(α β:k)(P:Polynomial k):aHn α β (cc P)=cc P:=
 algHom_C _ _
theorem aHp(α β:k)(i:Coord):aHn α β (xx i) =
  ![cc (Polynomial.C β)+aGe α,xx 0,-2*xx 1,6*xx 2] i:=
 aeval_X _ _
def transfer(α β:k):ahI k →ₗ[k] ahI k:=
 (aHn α β).toLinearMap.restrictScalars k
theorem aHl(α β:k)(F:ahI k):transfer α β F=aHn α β F:=rfl
def closed(α:k)(m:ℕ):Ideal (ahI k):=
 Ideal.span {aGg α^m}
def aFD(α β:k)(m:ℕ):ahI k →ₗ[k] (ahI k ⧸ closed α m):=
 (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap.comp (transfer α β)
theorem aFE:
  F∈LinearMap.ker (aFD α β m)↔aGg α^m∣aHn α β F:=by
 rw[LinearMap.mem_ker]
 change Ideal.Quotient.mk (closed α m) (aHn α β F)=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]
end aaa.adI
end
end
section
/-! Count the selected low contact columns; the later-column elimination will show they span. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def ajE(w l m:ℕ)(x:Shape):=
 asd.fee w l m (x 0) (x 1) (x 2) (x 3)
def aef(a w l m:ℕ):=
 (entries a w l).sigma (fun x=>range (ajE w l m x))
def cost(a w l m:ℕ):=
 ∑x∈entries a w l,ajE w l m x
theorem aFC(a w l m:ℕ):(aef a w l m).card=cost a w l m:=by
 simp[aef,card_sigma,cost]
abbrev Image(α:k) (m:ℕ):=ahI k ⧸ closed α m
def project(α:k)(m:ℕ):ahI k →ₗ[k] Image α m:=
 (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap
theorem aGV:project α m F=0↔aGg α^m∣F:=by
 change Ideal.Quotient.mk (closed α m) F=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]
def col(α:k)(m:ℕ)(x:Shape)(i:ℕ):Image α m:=
 project α m ((aHr α).raw i (x 0) (x 1) (x 2) (x 3))
def ahE(α:k)(a w l m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(aef a w l m)=>col α m j.val.1 j.val.2)
instance aF5:Module.Finite k (ahE α a w l m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem aG4(α:k)(a w l m:ℕ):
  finrank k (ahE α a w l m)≤cost a w l m:=by
 rw[ahE,←aFC,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem aFH(hx:x∈entries a w l)(hi:i<ajE w l m x)(α:k):
  col α m x i∈ahE α a w l m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
end aaa.adI
end
end
section
/-! Projection onto the required homogeneous part enforces the first cap throughout ticket elimination. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open abk.Geometry.anM
theorem aGi(α:k)(n:ℕ):IsHomogeneous (aGg α^n) 0:=by
 simpa only[zero_mul,aGg] using (isHomogeneous_C (σ:=Coord) (aGn α)).pow n
theorem aGf(α:k):IsHomogeneous (aGe α) 1:=by
 have h₀:IsHomogeneous (aGg α) 0:=isHomogeneous_C Coord _
 unfold aGe
 exact(((h₀.mul (isHomogeneous_X (Polynomial k) _)).add
  ((aGi α 2).mul (isHomogeneous_X (Polynomial k) _))).add
   ((aGi α 3).mul (isHomogeneous_X (Polynomial k) _))).add ((aGi α 4).mul (isHomogeneous_X (Polynomial k) _))
theorem aGX(α:k)(h a b c d:ℕ):
  IsHomogeneous ((aHr α).raw h a b c d) (a+b+c+d):=by
 have hv:IsHomogeneous ((aHr α).v) 1:=isHomogeneous_X (Polynomial k) _
 have hw:IsHomogeneous ((aHr α).w) 1:=(isHomogeneous_X (Polynomial k) _).neg
 have hz:IsHomogeneous ((aHr α).z) 1:=isHomogeneous_X (Polynomial k) _
 simpa only[Jet.raw,aHr,one_mul,zero_add] using
  ((((aGi α h).mul ((aGf α).pow a)).mul (hv.pow b)).mul (hw.pow c)).mul (hz.pow d)
theorem aGY(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l):project α m ((aHr α).raw h a b c d)∈ahE α n w l m:=by
 let q:=a+b+c+d
 let U:=(ahE α n w l m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 have hz:∀v,(aHr α).t^m∣v→v∈V:=by
  intro v hv
  change project α m (homogeneousComponent q v)∈ahE α n w l m
  have hh:project α m (homogeneousComponent q v)=0:=by
   rw[aGV]
   change aGg α^m∣v at hv
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
   intro i
   rw[coeff_homogeneousComponent]
   split
   · exact hv i
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→h<asd.fee w l m a b c d →
   (aHr α).raw h a b c d∈V:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q ((aHr α).raw h a b c d))∈ahE α n w l m
  rw[homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    exact aFH (x:=vec a b c d) (entry.mpr
     ⟨by rw[adW];exact he ▸ ha,by rw[ad8];exact hw,hd⟩) hh α
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.reduce (h:=h) (a:=a) (adO α) hz hs hw hd
 change project α m (homogeneousComponent q ((aHr α).raw h a b c d))∈ahE α n w l m at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
end aaa.adI
end
end
section
/-! Scalar multiples, translation in the zeroth jet, and arbitrary physical polynomial coefficients. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem aGd(β:k)(F:ahI k):
  β•F=cc (Polynomial.C β)*F:=by
 rw[Algebra.smul_def]
 rfl
theorem aG0(α:k)(h a b c d:ℕ):
  (aHr α).raw (h+1) a b c d=aGg α*(aHr α).raw h a b c d:=by
 simp only[aHr,Jet.raw,pow_succ]
 ring
theorem aGZ(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈ahE α n w l m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (aGY α h m ha hw hd)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem aG9(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   ahE α n w l m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=aGZ α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hd
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
end aaa.adI
end
end
section
/-! The local map on the full polynomial box has rank at most the ticket fee. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem aGq(x:Shape)(P:Polynomial k):monomial x P =
  cc P*xx 0^(x 0)*xx 1^(x 1)*xx 2^(x 2)*xx 3^(x 3):=by
 rw[monomial_eq,x.prod_fintype _ (fun _=>pow_zero _)]
 simp[Fin.prod_univ_succ,mul_assoc]
theorem aGr(α β:k)(m:ℕ)(hx:x∈entries a w l)(P:Polynomial k):
  aFD α β m (monomial x P)∈ahE α a w l m:=by
 obtain⟨ha,hw,hl⟩:=entry.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val,
  Matrix.head_cons,Matrix.tail_cons]
 have ht:=aG9 α β m ha hw hl (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def aGW(α β:k)(a w l m:ℕ):Submodule k (Image α m):=
 (box k a w l).map (aFD α β m)
theorem upper(α β:k)(a w l m:ℕ):
  aGW α β a w l m≤ahE α a w l m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>aGr α β m (mem_box.mp hF x hx) _
instance aF4:Module.Finite k (aGW α β a w l m):=
 Module.Finite.of_injective (Submodule.inclusion (upper ..))
  (Submodule.inclusion_injective _)
theorem aHs(α β:k)(a w l m:ℕ):
  finrank k (aGW α β a w l m)≤cost a w l m:=
 (Submodule.finrank_mono (upper ..)).trans (aG4 ..)
end aaa.adI
end
end
section
/-! A polynomial coefficient space with independent finite lengths in the physical variable. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{S:Finset Shape}{g:Shape→ℕ}
abbrev Tape(k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ):=
 (x:S)→ Polynomial.degreeLT k (g x.val)
def pack(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Tape k S g →ₗ[k] ahI k where
 toFun v:= ∑x:S,monomial x.val (v x).val
 map_add' v w:=by
  simp only[Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
 map_smul' c v:=by
  simp only[Pi.smul_apply,SetLike.mk_smul_mk,Submodule.coe_smul_of_tower,
   RingHom.id_apply,Finset.smul_sum,smul_monomial]
theorem aGt(v:Tape k S g)(x:S):
  (pack k S g v).coeff x.val=(v x).val:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
 simp
theorem aGv(v:Tape k S g)(hx:x∉S):
  (pack k S g v).coeff x=0:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
 refine sum_eq_zero fun y _=> ?_
 split
 · next he=>exact False.elim (hx (he ▸ y.property))
 rfl
theorem aGu(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Function.Injective (pack k S g):=by
 intro x y he
 ext i:1
 exact Subtype.ext (by rw[←aGt,he,aGt])
def aG5(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):=
 LinearMap.range (pack k S g)
instance aHi:Module.Finite k (Tape k S g):=by
 have(x:S):Module.Finite k (Polynomial.degreeLT k (g x.val)):=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
   (Polynomial.degreeLTEquiv k (g x.val)).injective
 unfold Tape
 infer_instance
instance aHg:Module.Finite k (aG5 k S g):=by
 unfold aG5
 infer_instance
theorem aHh(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  finrank k (Tape k S g)= ∑x∈S,g x:=by
 unfold Tape
 rw[Module.finrank_pi_fintype]
 simp only[(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
 exact Finset.sum_attach _ _
theorem aG6(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  finrank k (aG5 k S g)= ∑x∈S,g x:=by
 rw[aG5,LinearMap.finrank_range_of_inj (aGu ..),aHh]
end aaa.adI
end
end
section
/-! An exact support description and dimension formula for a physical height cutoff. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{S:Finset Shape}{g:Shape→ℕ}
theorem aG7:F∈aG5 k S g↔
  ∀x∈F.support,x∈S∧(F.coeff x).natDegree<g x:=by
 constructor
 · rintro ⟨v,rfl⟩ x hx
   have he:=mem_support_iff.mp hx
   have hs:x∈S:=by
    by_contra hh
    exact he (aGv v hh)
   refine⟨hs,?_⟩
   rw[Polynomial.natDegree_lt_iff_degree_lt he,←Polynomial.mem_degreeLT]
   have ht:=aGt v ⟨x,hs⟩
   exact ht.symm ▸ (v ⟨x,hs⟩).property
 intro h
 have hc (x:S):F.coeff x∈Polynomial.degreeLT k (g x):=by
  by_cases hx:x.val∈F.support
  · rw[Polynomial.mem_degreeLT,←Polynomial.natDegree_lt_iff_degree_lt (mem_support_iff.mp hx)]
    exact(h _ hx).2
  rw[notMem_support_iff.mp hx]
  exact Submodule.zero_mem _
 let v:Tape k S g:=fun x=>⟨_,hc x⟩
 refine⟨v,?_⟩
 ext x:1
 by_cases hx:x∈S
 · exact aGt v ⟨x,hx⟩
 rw[aGv v hx]
 exact(notMem_support_iff.mp (fun he=>hx (h _ he).1)).symm
def awu(k:Type)[Field k](a w l d n:ℕ):=
 aG5 k (entries a w l) (fun x=>n-d*x.degree)
def aFJ(a w l d n:ℕ):=
 ∑x∈entries a w l,(n-d*x.degree)
instance aGz:Module.Finite k (awu k a w l d n):=aHg
theorem aGy(k:Type)[Field k](a w l d n:ℕ):
  finrank k (awu k a w l d n)=aFJ a w l d n:=aG6 ..
theorem aGx:F∈awu k a w l d n↔
  ∀x∈F.support,x∈entries a w l∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[awu,aG7]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem aGw:awu k a w l d n≤box k a w l:=
 fun _ hF=>mem_box.mpr fun x hx=>(aGx.mp hF x hx).1
theorem aGA(hn:0<n):
  F∈awu k a w l d n↔F∈box k a w l∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨aGw h,?_⟩
   have he:altitude d F≤n-1:=by
    refine aFw.mpr fun x hx=> ?_
    have:=(aGx.mp h _ hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact aGx.mpr fun x hx=>⟨mem_box.mp h₁ x hx,(af6 d F x hx).trans_lt h₂⟩
end aaa.adI
end
end
section
/-! Rank inequalities for a simultaneous collection of constraints with varying codomains. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M N I:Type} [AddCommGroup M][Module k M][AddCommGroup N][Module k N]
 {V W:Submodule k M} [Module.Finite k V][Module.Finite k W]
 {P:I→Type} [∀i,AddCommGroup (P i)] [∀i,Module k (P i)][Fintype I]
theorem aFO(g:M →ₗ[k] N)(h:∀x∈V,g x=0→x∈W):
  finrank k V≤finrank k (V.map g)+finrank k W:=by
 let f:=g.domRestrict V
 let b:=V.subtype.comp (LinearMap.ker f).subtype
 have hb:Function.Injective b:=
  (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
 have hf:LinearMap.range b≤W:=by
  rintro _ ⟨x,rfl⟩
  exact h x.val x.val.property (LinearMap.mem_ker.mp x.property)
 have hr:=Submodule.finrank_mono hf
 rw[LinearMap.finrank_range_of_inj hb] at hr
 rw[←LinearMap.range_domRestrict,←f.finrank_range_add_finrank_ker]
 exact Nat.add_le_add_left hr _
theorem aGD(g:∀i,M →ₗ[k] P i)(V:Submodule k M)[Module.Finite k V]:
  finrank k (V.map (LinearMap.pi g))≤ ∑i,finrank k (V.map (g i)):=by
 let f (i:I):=(g i).domRestrict V
 let F:=LinearMap.pi fun i=>(f i).rangeRestrict
 let G:(∀i,LinearMap.range (f i)) →ₗ[k] (∀i,P i):=
  LinearMap.pi fun i=>(LinearMap.range (f i)).subtype.comp (LinearMap.proj i)
 have hh:V.map (LinearMap.pi g)≤LinearMap.range G:=by
  rintro _ ⟨x,hx,rfl⟩
  exact⟨F ⟨x,hx⟩,rfl⟩
 have hr:=(Submodule.finrank_mono hh).trans G.finrank_range_le
 rw[Module.finrank_pi_fintype] at hr
 refine hr.trans_eq (sum_congr rfl fun i _=> ?_)
 rw[←LinearMap.range_domRestrict]
theorem aHb(g:∀i,M →ₗ[k] P i)(h:∀x∈V,(∀i,g i x=0)→x∈W):
  finrank k V≤(∑i,finrank k (V.map (g i)))+finrank k W:=
 (aFO (LinearMap.pi g) (fun x hx he=>h x hx (fun i=>congrFun he i))).trans
  (Nat.add_le_add_right (aGD g V) _)
end aaa.adI
end
end
section
/-! Filter the simultaneous physical kernel by height. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
def accepts(pin msg:ι→k)(m:ℕ)(F:ahI k):=
 ∀i,aGg (pin i)^m∣aHn (pin i) (msg i) F
def aHu(pin msg:ι→k)(m a w l d n:ℕ):=
 awu k a w l d n⊓LinearMap.ker (LinearMap.pi fun i=>aFD (pin i) (msg i) m)
theorem aGp:
  F∈aHu pin msg m a w l d n↔F∈awu k a w l d n∧accepts pin msg m F:=by
 rw[aHu,Submodule.mem_inf,LinearMap.mem_ker]
 exact and_congr_right' (show _↔_ from
  ⟨fun he i=>aFE.mp (LinearMap.mem_ker.mpr (congrFun he i)),
   fun hx=>funext fun i=>LinearMap.mem_ker.mp (aFE.mpr (hx i))⟩)
instance aHw:Module.Finite k (aHu pin msg m a w l d n):=by
 let h:IsNoetherian k (awu k a w l d n):=isNoetherian_of_isNoetherianRing_of_finite k (awu k a w l d n)
 exact Module.Finite.of_injective (Submodule.inclusion (inf_le_left:
  aHu pin msg m a w l d n≤awu k a w l d n))
  (Submodule.inclusion_injective _)
theorem aHx(pin msg:ι→k)(m a w l d:ℕ):
  aHu pin msg m a w l d 0= ⊥ := by
 apply eq_bot_iff.mpr
 intro F hF
 obtain⟨hp,_⟩:=aGp.mp hF
 rw[Submodule.mem_bot]
 by_contra he
 obtain⟨x,hx⟩:=support_nonempty.mpr he
 exact Nat.not_lt_zero _ (aGx.mp hp _ hx).2
theorem aHv[Fintype ι](pin msg:ι→k)(m a w l d n:ℕ):
  aFJ a w l d n≤Fintype.card ι*cost a w l m+finrank k (aHu pin msg m a w l d n):=by
 rw[←aGy k]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=awu k a w l d n)
  (W:=aHu pin msg m a w l d n) (fun i=>aFD (pin i) (msg i) m)
  (fun G hG he=>aGp.mpr
   ⟨hG,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (show _≤aGW (pin i) (msg i) a w l m from Submodule.map_mono aGw)).trans (aHs ..)
theorem pick[Fintype ι](pin msg:ι→k)
  (hh:Fintype.card ι*cost a w l m<aFJ a w l d n):
  ∃F∈aHu pin msg m a w l d n,F≠0:=by
 by_contra! he
 have hz:aHu pin msg m a w l d n= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 have ht:=aHv pin msg m a w l d n
 rw[hz,finrank_bot,Nat.add_zero] at ht
 exact hh.not_ge ht
end aaa.adI
end
end
section
/-! A common row order for the physical source, local fee and auxiliary moments. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open abk.Geometry.anM
def loop(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>loop f n+f n
theorem loop_eq(f:ℕ→ℕ)(n:ℕ):loop f n= ∑x∈range n,f x:=by
 induction n with
 | zero=>simp[loop]
 | succ n ih=>rw[loop,ih,sum_range_succ]
def rows(w l:ℕ)(g:ℕ→ℕ→ℕ→ℕ):=
 loop (fun d=>if d≤l then
  loop (fun c=>loop (fun b=>g b c d) (w-3*d-2*c+1)) ((w-3*d)/2+1) else 0)
  (w/3+1)
theorem aG2{g:ℕ→ℕ→ℕ→ℕ}{f:Shape→ℕ}
  (he:∀b c d,b+2*c+3*d≤w→d≤l →
   g b c d= ∑i∈range (a+1-(b+c+d)),f (vec i b c d)):
  rows w l g= ∑x∈entries a w l,f x:=by
 rw[entries,sum_filter,sum_subtype _ (p:=fun x=>x∈flat.region a w)
  (fun _=>Set.mem_toFinset)]
 rw[aAc (aBX aCj) (aBY aCj) Dp a w (fun x=>if x 3≤l then f x else 0)]
 simp only[rows,loop_eq,weights,one_mul]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 split
 · rename_i hh
   refine sum_congr rfl fun c hc=>sum_congr rfl fun b hb=> ?_
   rw[mem_range] at hc hb
   rw[he _ _ _ (by omega) hh,show b+c+d=d+c+b by omega]
   refine sum_congr rfl fun i _=> ?_
   rw[ite_eq_left (show vec i b c d 3≤l from hh)]
 rename_i hh
 symm
 refine sum_eq_zero fun c _=>sum_eq_zero fun b _=>sum_eq_zero fun i _=> ?_
 exact ite_eq_right (show ¬vec i b c d 3≤l from hh)
end aaa.adI
end
end
section
/-! Identify the generated width faces with the physical row loops. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI abk.asb
def stack(w:ℕ):=(range (w/3+1)).sigma fun d=>
 (range ((w-3*d)/2+1)).sigma fun c=>range (w-3*d-2*c+1)
theorem aG3(w:ℕ)(f:ℕ→ℕ→ℕ→ℕ):
  adI.rows w w f =
   ∑x∈stack w,f x.2.2 x.2.1 x.1:=by
 simp only[stack,sum_sigma,adI.rows,loop_eq]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 rw[ite_eq_left (by omega)]
theorem aHk(w:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(F:Cell→ℤ)
  (h:∀b c d s,b+2*c+3*d+s=w→(f b c d:ℤ)=F (b,c,d,s)):
  (adI.rows w w f:ℤ)= ∑x∈aru w,F x:=by
 rw[aG3,Nat.cast_sum]
 symm
 refine sum_nbij' (fun x=>⟨x.2.2.1,x.2.1,x.1⟩)
  (fun x=>(x.2.2,x.2.1,x.1,w-(x.2.2+2*x.2.1+3*x.1))) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨b,c,d,s⟩ hx
   rw[art] at hx
   simp only[stack,mem_sigma,mem_range]
   omega
 · rintro ⟨d,c,b⟩ hx
   simp only[stack,mem_sigma,mem_range] at hx
   rw[art]
   change b+2*c+3*d+(w-(b+2*c+3*d))=w
   omega
 · rintro ⟨b,c,d,s⟩ hx
   rw[art] at hx
   simp only[Prod.mk.injEq,true_and]
   omega
 · rintro ⟨d,c,b⟩ _
   rfl
 rintro ⟨b,c,d,s⟩ hx
 exact(h b c d s (art.mp hx)).symm
theorem aFN(ha:w≤a)(m:ℕ):
  (cost a w w m:ℤ)=pick w m aqK-pick w (w+m-a) arK:=by
 rw[←ae4 ha]
 let f b c d:= ∑i∈range (a+1-(b+c+d)),asd.fee w w m i b c d
 have he:adI.rows w w f=cost a w w m:=by
  refine aG2 fun _ _ _ _ _=>rfl
 rw[←he]
 refine aHk _ _ _ fun b c d s hx=> ?_
 simp only[f,charge,Nat.cast_sum,asd.fee,asd.unbounded (by omega:b+2*c+3*d≤w),
  aqm,gap,show w-(b+2*c+3*d)=s by omega]
end aaa.Biv
end
end
section
/-! Closed constant-size rank formula for every box with total degree at least its width. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def asNat(x:apW):=x.1-x.2
theorem aFz{x:apW}(h:arR x=(n:ℤ)):asNat x=n:=by
 unfold asNat
 unfold arR at h
 omega
def aFL(a w m:ℕ):=
 asNat (aax (aFZ m w) (invert (aF1 w (w+m-a))))
theorem aFM(ha:w≤a)(m:ℕ):
  adI.cost a w w m=aFL a w m:=by
 have hg:pick w m aqK=arR (report 4 asN m w):=
  Frame.read asP asO m w
 have hy:pick w (w+m-a) arK=arR (report 6 atr w (w+m-a)):=
  Frame.read att ats w (w+m-a)
 symm
 apply aFz
 rw[arV,arW,aF0,aF2,aFN ha,hg,hy,sub_eq_add_neg]
theorem aGU:adI.cost 7619 3284 3284 5684=9479105921458166:=by
 rewrite [aFM Dp]
 decide+kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem aG1:adI.cost 144500 63000 63000 107530=23712371000258606425945:=by
 rewrite [aFM Dp]
 decide+kernel
end aaa.Biv
end
end
section
/-! Transfer physical box counts and degree weights to the width sheets. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI abk.Geometry.anM
theorem aGT{x:Cell}(hx:x∈aru w):atb x≤w:=by
 rcases x with ⟨b,c,d,s⟩
 rw[art] at hx
 change b+c+d≤w
 omega
theorem aG8(a w:ℕ)(f:Shape→ℕ)(F:Cell→ℕ)
  (h:∀b c d s,b+2*c+3*d+s=w →
   ∑i∈range (a+1-(b+c+d)),f (vec i b c d)=F (b,c,d,s)):
  ∑x∈adI.entries a w w,f x= ∑x∈aru w,F x:=by
 let g b c d:= ∑i∈range (a+1-(b+c+d)),f (vec i b c d)
 have he:adI.rows w w g= ∑x∈adI.entries a w w,f x:=aG2 fun _ _ _ _ _=>rfl
 rw[←he]
 apply Nat.cast_injective (R:=ℤ)
 rw[Nat.cast_sum]
 exact aHk _ _ (fun x=>(F x:ℤ)) fun b c d s hx=>congrArg Nat.cast (h b c d s hx)
def aHc(a w:ℕ):=(adI.entries a w w).card
def aFP(a w:ℕ):= ∑x∈adI.entries a w w,x.degree
def aFV(a w:ℕ):= ∑x∈adI.entries a w w,(x 1+x 2+x 3)
def aGP(a w:ℕ):= ∑x∈aru w,(a-atb x+2).choose 3
theorem aHd(a w:ℕ):
  aHc a w= ∑x∈aru w,(a+1-atb x):=by
 have hh:aHc a w=∑_∈adI.entries a w w,(1:ℕ):=by simp[aHc]
 rw[hh]
 refine aG8 _ _ _ _ fun b c d s _=> ?_
 rw[sum_const,card_range,smul_eq_mul,mul_one]
 rfl
theorem aFS(a w:ℕ):
  aFP a w= ∑x∈aru w,∑i∈range (a+1-atb x),(i+atb x):=by
 refine aG8 _ _ _ _ fun b c d s _=> ?_
 refine sum_congr rfl fun i _=> ?_
 rw[adW]
 change i+b+c+d=i+(b+c+d)
 omega
theorem aFY(a w:ℕ):
  aFV a w= ∑x∈aru w,(a+1-atb x)*atb x:=by
 refine aG8 _ _ _ _ fun b c d s _=> ?_
 change ∑_∈range (a+1-(b+c+d)),(b+c+d)=(a+1-(b+c+d))*(b+c+d)
 rw[sum_const,card_range,smul_eq_mul]
end aaa.Biv
end
end
section
/-! Telescoping first and cubic sums on the pure-variable fiber. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem aFT(hp:p≤a):
  2*(∑i∈range (a+1-p),(i+p))+p^2=a*(a+1)+p:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hp
 rw[show p+k+1-p=k+1 by omega,sum_add_distrib,sum_const,card_range,smul_eq_mul,
  Nat.mul_add 2,mul_comm 2 (∑i∈range (k+1),i),sum_range_id_mul_two,Nat.add_sub_cancel]
 ring
theorem aFF(k:ℕ):6*(k+2).choose 3=k*(k+1)*(k+2):=by
 have hh:=Nat.descFactorial_eq_factorial_mul_choose (k+2) 3
 rw[show Nat.factorial 3=6 from rfl] at hh
 rw[←hh,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_zero,show k+2-2=k by omega,show k+2-1=k+1 by omega,Nat.sub_zero]
 ring
theorem aGS(hp:p≤a):
  6*(a-p+2).choose 3+(3*a^2+6*a+2)*p+p^3=a*(a+1)*(a+2)+(3*a+3)*p^2:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hp
 rw[Nat.add_sub_cancel_left,aFF]
 ring
def aiJ(a w:ℕ):=(a+1)*asS 0 w-asS 1 w
def aFQ(a w:ℕ):=(a*(a+1)*asS 0 w+asS 1 w-asS 2 w)/2
def aFW(a w:ℕ):=(a+1)*asS 1 w-asS 2 w
def aGQ(a w:ℕ):=
 (a*(a+1)*(a+2)*asS 0 w+(3*a+3)*asS 2 w -
  ((3*a^2+6*a+2)*asS 1 w+asS 3 w))/6
theorem aGo(ha:w≤a):aHc a w=aiJ a w:=by
 have he:aHc a w+asS 1 w=(a+1)*asS 0 w:=by
  rw[aHd,←asT Dp,←asT Dp,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have:=(aGT hx).trans ha
  rw[pow_one,pow_zero,mul_one]
  omega
 rw[aiJ,←he,Nat.add_sub_cancel]
theorem aFR(ha:w≤a):aFP a w=aFQ a w:=by
 have he:2*aFP a w+asS 2 w=a*(a+1)*asS 0 w+asS 1 w:=by
  rw[aFS,←asT Dp,←asT Dp,←asT Dp,
   mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  rw[pow_zero,mul_one,pow_one]
  exact aFT ((aGT hx).trans ha)
 rw[aFQ,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ Dp]
end aaa.Biv
end
end
section
/-! Physical source costs, pole weights and the linear bound for positive-part columns. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem aFX(ha:w≤a):aFV a w=aFW a w:=by
 have he:aFV a w+asS 2 w=(a+1)*asS 1 w:=by
  rw[aFY,←asT Dp,←asT Dp,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have:=(aGT hx).trans ha
  rw[pow_one,sq,←add_mul,Nat.sub_add_cancel (by omega)]
 rw[aFW,←he,Nat.add_sub_cancel]
theorem aGR(ha:w≤a):aGP a w=aGQ a w:=by
 have he:6*aGP a w+((3*a^2+6*a+2)*asS 1 w+asS 3 w)=
   a*(a+1)*(a+2)*asS 0 w+(3*a+3)*asS 2 w:=by
  simp only[aGP,←asT (by decide:0≤3),←asT (by decide:1≤3),
   ←asT (by decide:2≤3),←asT (by decide:3≤3),mul_sum,←sum_add_distrib,
   pow_zero,mul_one,pow_one]
  refine sum_congr rfl fun x hx=> ?_
  rw[←add_assoc,aGS ((aGT hx).trans ha)]
 rw[aGQ,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ Dp]
theorem aGm(a w d n:ℕ):
  n*aHc a w≤adI.aFJ a w w d n+d*aFP a w:=by
 rw[aHc,mul_comm,←smul_eq_mul,←sum_const,adI.aFJ,aFP,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem aGk(hn:d*a≤n)(w:ℕ):
  n*aHc a w=adI.aFJ a w w d n+d*aFP a w:=by
 rw[aHc,mul_comm,←smul_eq_mul,←sum_const,adI.aFJ,aFP,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (adI.entry.mp hx).1).trans hn)).symm
theorem aGl(ha:w≤a)(hn:d*a≤n):
  adI.aFJ a w w d n=n*aiJ a w-d*aFQ a w:=by
 rw[←aGo ha,←aFR ha,aGk hn,Nat.add_sub_cancel]
end aaa.Biv
end
end
section
/-! Adjoin a label variable of prescribed degree to any linear coefficient space. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R][Algebra k R]{V W:Submodule k R}{P Q:Polynomial R}
def collect(l:ℕ)(V:Submodule k R):(Fin (l+1)→V) →ₗ[k] Polynomial R where
 toFun f:=Polynomial.ofFn (l+1) fun i=>(f i).val
 map_add' f g:=by
  change Polynomial.ofFn (l+1) ((fun i=>(f i).val)+(fun i=>(g i).val))=_
  rw[map_add]
 map_smul' c f:=by
  change Polynomial.ofFn (l+1) (c•(fun i=>(f i).val))=_
  rw[LinearMap.map_smul_of_tower]
  rfl
theorem aFI(l:ℕ)(V:Submodule k R):Function.Injective (collect l V):=by
 intro f g he
 have hh:=Polynomial.injective_ofFn (R:=R) (l+1) he
 exact funext fun i=>Subtype.ext (congrFun hh i)
def ahN(l:ℕ)(V:Submodule k R):Submodule k (Polynomial R):=
 LinearMap.range (collect l V)
theorem ag5:
  P∈ahN l V↔P.natDegree≤l∧ ∀i,P.coeff i∈V:=by
 constructor
 · rintro ⟨x,rfl⟩
   change (Polynomial.ofFn (l+1) (fun i=>(x i).val)).natDegree≤l∧_
   refine⟨Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _),fun i=> ?_⟩
   change (Polynomial.ofFn (l+1) (fun i=>(x i).val)).coeff i∈V
   rcases lt_or_ge i (l+1) with hi|hi
   · rw[Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
     exact(x _).property
   rw[Polynomial.ofFn_coeff_eq_zero_of_ge _ hi]
   exact V.zero_mem
 rintro ⟨hd,h⟩
 refine⟨fun i=>⟨P.coeff i.val,h _⟩,?_⟩
 exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (n:=l+1) (Nat.lt_succ_of_le hd)
theorem afg(hl:l≤m)(hv:V≤W):ahN l V≤ahN m W:=by
 intro P hP
 obtain⟨hd,h⟩:=ag5.mp hP
 exact ag5.mpr ⟨hd.trans hl,fun i=>hv (h i)⟩
instance ahP [Module.Finite k V]:Module.Finite k (ahN l V):=by
 unfold ahN
 infer_instance
theorem ahO(l:ℕ)(V:Submodule k R)[Module.Finite k V]:
  finrank k (ahN l V)=(l+1)*finrank k V:=by
 rw[ahN,LinearMap.finrank_range_of_inj (aFI ..),Module.finrank_pi_fintype]
 simp[smul_eq_mul]
end aaa.aab
end
end
section
/-! A finite physical slice and its unrestricted label box. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
abbrev ahJ(k:Type) [Field k]:=Polynomial (ahI k)
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def ahS(k:Type)[Field k](l a w:ℕ):=
 ahN l (box k a w w)
def aBV(k:Type)[Field k](l a w h:ℕ):=
 ahN l (awu k a w w 0 h)
def aGB(k:Type)[Field k](l a w d n:ℕ):=
 ahN l (awu k a w w d n)
theorem ahL:P∈ahS k l a w↔P.natDegree≤l∧ ∀i,P.coeff i∈box k a w w:=
 ag5
theorem aF9:
  P∈aBV k l a w h↔P.natDegree≤l∧ ∀i,P.coeff i∈awu k a w w 0 h:=
 ag5
theorem aHf:aBV k l a w h≤ahS k l a w:=afg le_rfl aGw
theorem ajv:aGB k l a w d n≤ahS k l a w:=
 afg le_rfl aGw
instance aF3:Module.Finite k (aGB k l a w d n):=by
 unfold aGB
 infer_instance
instance aF6:Module.Finite k (aBV k l a w h):=aF3
theorem aHe(k:Type)[Field k](l a w h:ℕ):
  finrank k (aBV k l a w h)=(l+1)*(h*aHc a w):=by
 rw[aBV,ahO,aGy,aFJ]
 simp[aHc,smul_eq_mul,mul_comm]
theorem aHj(hh:0<h):
  F∈awu k a w w 0 h↔F∈box k a w w∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨aGw hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (aGx.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact aGx.mpr fun x hx=>⟨mem_box.mp hF x hx,by simpa using hg x⟩
end aaa.aab
end
end
section
/-! Homogeneous substitution on one label variable without dividing at the pole. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R]{P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
def polar(l:ℕ)(x y:Polynomial R):Polynomial R →ₗ[R] Polynomial R:=
 (MvPolynomial.aeval ![x,y]).toLinearMap.comp (Polynomial.homogenizeLM l)
theorem aGI(P:Polynomial R)(l:ℕ)(x y:Polynomial R):
  polar l x y P=MvPolynomial.aeval ![x,y] (P.homogenize l):=rfl
theorem aGF(l:ℕ)(x y:Polynomial R)(a:R)(P:Polynomial R):
  polar l x y (CV a*P)=CV a*polar l x y P:=by
 rw[aGI,Polynomial.homogenize_C_mul,map_mul,MvPolynomial.aeval_C,aGI]
 rfl
theorem aGE(l:ℕ)(x y:Polynomial R)(a:R):
  polar l x y (CV a)=CV a*y^l:=by
 rw[aGI,Polynomial.homogenize_C,map_mul,MvPolynomial.aeval_C,map_pow,MvPolynomial.aeval_X]
 rfl
theorem aGH(hi:i≤l)(x y:Polynomial R):
  polar l x y (XV^i)=x^i*y^(l-i):=by
 rw[aGI,Polynomial.homogenize_X_pow hi,map_mul,map_pow,map_pow,
  MvPolynomial.aeval_X,MvPolynomial.aeval_X]
 rfl
theorem aGG(x y:Polynomial R):polar 1 x y XV=x:=by
 simpa using aGH (le_rfl:1≤1) x y
theorem aGK(hp:P.natDegree≤l)(hq:Q.natDegree≤m)(x y:Polynomial R):
  polar (l+m) x y (P*Q)=polar l x y P*polar m x y Q:=by
 rw[aGI,Polynomial.homogenize_mul P Q hp hq,map_mul]
 rfl
theorem aGN(hp:P.natDegree≤l)(x y:Polynomial R):
  polar l x y P=∑i∈range (l+1),CV (P.coeff i)*x^i*y^(l-i):=by
 conv_lhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[aGF,aGH (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
theorem aGj(hx:x.natDegree≤1)(i:ℕ):(x^i).natDegree≤ i:=by
 simpa only[mul_one] using Polynomial.natDegree_pow_le_of_le i hx
theorem aGL(hu:u.natDegree≤1)(x y:Polynomial R)(i:ℕ):
  polar i x y (u^i)=polar 1 x y u^i:=by
 induction i with
 | zero=>rw[pow_zero,pow_zero,←map_one CV,aGE,pow_zero,map_one,mul_one]
 | succ i ih=>rw[pow_succ,aGK (aGj hu i) hu,ih,pow_succ]
end aaa.aab
end
end
section
/-! Composition law for homogeneous substitutions and translation of the label center. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R]{P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
theorem aGJ(hu:u.natDegree≤1)(hv:v.natDegree≤1)(x y:Polynomial R)(hi:i≤l):
  polar l x y (u^i*v^(l-i))=(polar 1 x y u)^i*(polar 1 x y v)^(l-i):=by
 have hg:=aGK (aGj hu i) (aGj hv (l-i)) x y
 rw[Nat.add_sub_of_le hi,aGL hu,aGL hv] at hg
 exact hg
theorem polar_comp(hp:P.natDegree≤l)(hu:u.natDegree≤1)
  (hv:v.natDegree≤1)(x y:Polynomial R):
  polar l x y (polar l u v P)=polar l (polar 1 x y u) (polar 1 x y v) P:=by
 rw[aGN hp,aGN hp,map_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[mul_assoc,aGF,aGJ hu hv x y (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
theorem aGM(hp:P.natDegree≤l)(c:R):
  polar l (CV c*XV) (CV c) P=CV c^l*P:=by
 rw[aGN hp]
 conv_rhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 have he:CV c^l=CV c^i*CV c^(l-i):=by
  rw[←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
 rw[he,mul_pow]
 ring
theorem aGO(hp:P.natDegree≤l)(U:R):
  Polynomial.taylor U P=polar l (XV+CV U) 1 P:=by
 rw[aGN hp]
 conv_lhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_pow,
  Polynomial.taylor_X,one_pow,mul_one]
theorem aHm(hp:P.natDegree≤l)(U:R)(x y:Polynomial R):
  polar l (x-CV U*y) y (Polynomial.taylor U P)=polar l x y P:=by
 have hu:(XV+CV U).natDegree≤1:=Polynomial.natDegree_add_le_of_degree_le
  Polynomial.natDegree_X_le (by simp)
 rw[aGO hp,polar_comp hp hu (by simp),map_add,aGG,aGE,pow_one,
  sub_add_cancel,←map_one CV,aGE,pow_one,map_one,one_mul]
end aaa.aab
end
end
section
/-! The full physical boxes are stable under triangular affine changes of variables. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def Stable(f:ahI k →ₐ[Polynomial k] ahI k):=
 ∀i:Coord,f (xx i)∈box k 1 i.val i.val
theorem aFA:F∈box k a w w↔
  abo (fun _=>1) a F∧abo Fin.val w F:=by
 rw[mem_box]
 constructor
 · intro h
   refine⟨fun x hx=> ?_,fun x hx=>(entry.mp (h _ hx)).2.1⟩
   rw[←Finsupp.degree_eq_weight_one]
   exact(entry.mp (h _ hx)).1
 intro h x hx
 have hi:ord x≤w:=h.2 x hx
 exact entry.mpr ⟨by rw[Finsupp.degree_eq_weight_one];exact h.1 x hx,hi,
  by rw[ad8] at hi;omega⟩
theorem aHt(i:Coord):(xx i:ahI k)∈box k 1 i.val i.val:=
 aFA.mpr ⟨abo.var _,abo.var _⟩
theorem aFK(P:Polynomial k):cc P∈box k a w w:=
 aFA.mpr ⟨(abo.const _).mono (Nat.zero_le _),(abo.const _).mono (Nat.zero_le _)⟩
theorem aGs(hf:F∈box k a w w)(hg:G∈box k b u u):
  F*G∈box k (a+b) (w+u) (w+u):=by
 rw[aFA] at hf hg ⊢
 exact⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
theorem aFG(P:Polynomial k)(hf:F∈box k a w w):
  cc P*F∈box k a w w:=by
 rw[aFA] at hf ⊢
 exact⟨hf.1.alo _,hf.2.alo _⟩
theorem Stable.aF8{f:ahI k →ₐ[Polynomial k] ahI k}
  (hf:Stable f)(hF:F∈box k a w w):f F∈box k a w w:=by
 rw[aFA] at hF ⊢
 constructor
 · refine hF.1.substitute f.toRingHom (fun c=> ?_) (fun i=>(aFA.mp (hf i)).1)
   exact(show f (cc c)=cc c from algHom_C ..).symm ▸ abo.const c
 refine hF.2.substitute f.toRingHom (fun c=> ?_) (fun i=>(aFA.mp (hf i)).2)
 exact(show f (cc c)=cc c from algHom_C ..).symm ▸ abo.const c
end aaa.adI
end
end
end
