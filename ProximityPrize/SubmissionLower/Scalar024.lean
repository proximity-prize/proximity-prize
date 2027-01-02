import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.BendRows
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.Scalar023
set_option Elab.async false
set_option linter.all false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open aaa
noncomputable section
namespace ce2.Raw
open aaa.aae
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def flip:MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k):=
 eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i=>Polynomial.C (MvPolynomial.X i))
theorem aED(p:Polynomial k):
  flip (MvPolynomial.C p)=Polynomial.map MvPolynomial.C p:=
 eval₂Hom_C ..
theorem aEE(i:Coord):
  flip (MvPolynomial.X i:MvPolynomial Coord (Polynomial k)) =
   Polynomial.C (MvPolynomial.X i):=
 by rw[flip,MvPolynomial.eval₂Hom_X']
theorem aEF(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  ((flip F).coeff n).coeff a=(F.coeff a).coeff n:=by
 induction F using MvPolynomial.induction_on generalizing a with
 | C p=>
  rw[aED,Polynomial.coeff_map,coeff_C,coeff_C]
  split<;>simp
 | add F G ih ih'=>
  rw[map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
 | mul_X F i ih=>
  rw[map_mul,aEE,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
  split<;>simp[ih]
def wide:MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k:=
 (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip
theorem aFr(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  (wide F).coeff (a.optionElim n)=(F.coeff a).coeff n:=by
 rw[←optionEquivLeft_coeff_coeff,←aEF]
 change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a=_
 rw[AlgEquiv.apply_symm_apply]
theorem aFs(h:F≠0):wide F≠0:=by
 intro he
 apply h
 ext a n
 rw[←aFr,he]
 simp
def weight(d:ℕ)(i:Option Coord):=i.elim 1 (fun _=>d)
theorem aFq(d n:ℕ)(a:Coord →₀ ℕ):
  Finsupp.weight (weight d) (a.optionElim n)=n+d*a.degree:=by
 rw[Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
  Finsupp.weight_eq_sum]
 simp only[weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
  Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
 exact congrArg (n+·) (sum_congr rfl (fun i _=>Nat.mul_comm ..))
end
section
section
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
end
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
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
 degree:R.totalDegree≤99
 order:index R≤40
 height:altitude 131071 R<73*178276
 afN:∀z∈f.aaR,eval (y z) (toE R)=0
 count:10000000000000000=f.aaR.card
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
theorem aHa(hr:Seed f y R):altitude 131071 H<73*178276:=
 (aFv _ hr.ne h.divides).trans_lt hr.height
theorem box(hr:Seed f y R):ayJ k (73*178276) (toE H):=
 aze (aFw.mp (h.aHa hr).le)
theorem degree(hr:Seed f y R):H.totalDegree≤99:=
 (aFU hr.ne h.divides).trans hr.degree
theorem bound(hr:Seed f y R):index H≤40:=
 (aGa hr.ne h.divides).trans hr.order
theorem short(hr:Seed f y R):aeU k (toE H):=
 (h.box hr).short Dp (((ajn H).le.trans (h.degree hr)).trans Dp)
theorem native:aaa.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
end Atom
end
end
end ce2.Raw
end
namespace ce2.adI
export aaa.adI (
 Shape ahI ord ad8 adW entries entry box
 mem_box aFB aF7 aGn aGg aGh aGe aHr
 adO aHn aHo aHp transfer aHl closed aFD
 aFE ajE aef cost aFC Image project aGV
 col ahE aG4 aFH aGi aGf aGX aGY
 aGd aG0 aGZ aG9 aGq aGr aGW upper
 aHs Tape pack aGt aGv aGu aG5 aHh
 aG6 aG7 awu aFJ aGy aGx aGw aGA
 aFO aGD aHb accepts aHu aGp aHx aHv
 pick loop loop_eq rows aG2 Stable aFA aHt
 aFK aGs aFG aH2 aH1 aH5 aIx aH4
 aH3 delta recover aJc aH0 aIS defect aIu
 tick state aI8 aJa aI9 aI7 aHB aI0
 aHZ aIR aI5 aHK aI6 aIZ aIm aIY
 aHN aH8 aHI aIo aIq aHW aHV adu
 aI1 aI2 normalized aIv aIw aIy aHA register
 aIT aIz aIc Balanced aHS aII aIp aIk
 aHT aHO aHP aIH aHL aIl ajj aIG
 aIX aHX aHY shadow aIr aI4 aHM aIt
 aI3 aIs aJG aJF aJE abG arc aJf
 aJH aJJ aJK aKa aKl point aJg arrange
 inverse aJd aKb aJI aJL aJC aJD aJM
 aJB aJA aKZ aKW aK0 aK2 aK1 aLh
 aLp aLo aK3 auB aKT aKw aKX aKr
 ajr aKY aK4 aKn aKm)
end ce2.adI
namespace ce2.Biv
section
export aaa.Biv (
 stack aG3 aHk aFN asNat aFz aFL aFM
 aGT aG8 aHc aFP aFV aGP aHd aFS
 aFY aFT aFF aGS aiJ aFQ aFW aGQ
 aGo aFR aFX aGR aGm aGk aGl)
end
section
theorem aGU:adI.cost 7619 3284 3284 5645=9319634408498572:=by
 rewrite [aFM Dp]
 decide+kernel
theorem aG1:adI.cost 148213 63000 63000 110383=25301482121723087055195:=by
 rewrite [aFM Dp]
 decide+kernel
end
end ce2.Biv
noncomputable section
namespace ce2.Raw
open aaa.aae
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def aPx(y:K→ Coord→E)(T:Finset K)(F:MvPolynomial Coord (Polynomial k)):=
 T.filter fun z=>eval (y z) (toE F)=0
theorem aPy(y:K→ Coord→E)(T:Finset K)
  (F G:MvPolynomial Coord (Polynomial k)):
  aPx y T (F*G)=aPx y T F ∪ aPx y T G:=by
 ext z
 simp only[aPx,mem_filter,mem_union,map_mul,mul_eq_zero,and_or_left]
theorem aPz(hu:IsUnit F)(y:K→ Coord→E)(T:Finset K):
  aPx y T F= ∅ := by
 apply eq_empty_of_forall_notMem
 intro z hz
 exact((hu.map toE).map (eval (y z))).ne_zero (mem_filter.mp hz).2
theorem aPA (h : Prime H) (hu : index H = 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K)) :
    (aPx y T H).card ≤ H.totalDegree := by
  rcases Nat.eq_zero_or_pos H.totalDegree with hz|hb
  · have he := totalDegree_eq_zero_iff_eq_C.mp hz
    have hx : H.coeff 0 ≠ 0 := by
      intro hn
      exact h.ne_zero (by rw [he,hn,map_zero])
    have hq : (ν (H.coeff 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hx
    have hm : aPx y T H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have ht := (mem_filter.mp hz).2
      rw [he,map_C,eval_C] at ht
      exact hq ht
    simp [hm]
  have ht : TypeCap (toE H) H.totalDegree (index H) :=
    ⟨aER h hb,ajn _,ajo _⟩
  exact ht.single hu (hj.mono (show aPx y T H ⊆ T from filter_subset _ _))
    (fun z hz => (mem_filter.mp hz).2)
theorem aNp (W : aEl) (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (aPx y T H).card ≤ W.agx (index H)) :
    (aPx y T R).card ≤ R.totalDegree + W.agx (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [aPz hF]
  | h₃ F H hF hp ih =>
    have h₀ : (aPx y T H).card ≤ H.totalDegree + W.agx (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (aPA hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [aPy,totalDegree_mul_of_isDomain hp.ne_zero hF,
      aGc hp.ne_zero hF,W.aE5]
    exact (card_union_le ..).trans (by omega)
end
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def adu(f:Family)(y:K→ Coord→E)(D:MvPolynomial Coord (Polynomial k)):=
 f.aaR.filter fun x=>eval (y x) (toE D)≠0
def agI(f:Family)(y:K→ Coord→E)(D H:MvPolynomial Coord (Polynomial k)):=
 aPx y (adu f y D) H
def akt(f:Family)(y:K→ Coord→E)(H:MvPolynomial Coord (Polynomial k)):=
 aPx y f.aaR H
theorem aPS{z:K}:
  z∈agI f y D H↔(z∈f.aaR∧eval (y z) (toE D)≠0) ∧
   eval (y z) (toE H)=0:=by
 simp only[agI,aPx,adu,mem_filter]
theorem aPU(f:Family)(y:K→ Coord→E)
  (D H:MvPolynomial Coord (Polynomial k)):
  agI f y D H⊆akt f y H:=by
 intro z hz
 obtain⟨⟨hz,_⟩,hz'⟩:=aPS.mp hz
 exact mem_filter.mpr ⟨hz,hz'⟩
theorem aPT(f:Family)(y:K→ Coord→E)(H:MvPolynomial Coord (Polynomial k)):
  agI f y 1 H=akt f y H:=by
 simp[agI,adu,akt]
theorem aPW(f:Family)(y:K→ Coord→E)(D:MvPolynomial Coord (Polynomial k)):
  (akt f y D).card+(adu f y D).card=f.aaR.card:=
 (card_filter_add_card_filter_not (fun z=>eval (y z) (toE D)=0))
structure asc(f:Family) (y:K→ Coord→E)
  (R D:MvPolynomial Coord (Polynomial k))(W:aEl):Prop where
 divides:D∣R
 aE7:aB4 (toE D) f.aaR y 148213 63000 W.r W.t W.z
structure aPg(f:Family) (y:K→ Coord→E)
  (R D H:MvPolynomial Coord (Polynomial k))(W:aEl):Prop extends Atom R H where
 joint:D*H∣R
 aaS:W.agx (index H)<(agI f y D H).card
theorem Seed.search(h:Seed f y R)(g:Setup f y)(hd:D∣R)
  (hl:99+W.agx (40-index D)<(adu f y D).card):
  ∃H,aPg f y R D H W:=by
 obtain⟨F,rfl⟩:=hd
 have hn:=h.ne
 have ht:=right_ne_zero_of_mul hn
 have hx:aPx y (adu f y D) F=adu f y D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hd⟩:=mem_filter.mp hz
  have he:=h.afN z hz
  rw[map_mul,map_mul] at he
  exact(mul_eq_zero.mp he).resolve_left hd
 have hb:=(aFU hn (dvd_mul_left F D)).trans h.degree
 have hi:=h.order
 rw[aGc (left_ne_zero_of_mul hn) ht] at hi
 have hu:=W.aE6 (show index F≤40-index D by omega)
 by_contra! hh
 have ht':∀H,Atom F H→(aPx y (adu f y D) H).card≤W.agx (index H):=by
  intro H hH
  apply le_of_not_gt
  intro he
  exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
   mul_dvd_mul_left _ hH.divides,he⟩
 have hm:=aNp (T:=adu f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
 rw[hx] at hm
 exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))
end
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def Offset(b u n z:ℕ):=
 slice b u 148213 63000<((z:ℚ)+1)*((n:ℚ)-discard b u)
structure Rich(f:Family) (y:K→ Coord→E) (R H:MvPolynomial Coord (Polynomial k))
  (n:ℕ):Prop extends Atom R H where
 full:Full f y (toE H) H.totalDegree (index H) (akt f y H)
 aaS:n<(akt f y H).card
namespace aPg
variable(h:aPg f y R D H W)
include h
theorem aPw:
  Incidence f y (toE H) H.totalDegree (index H) (agI f y D H):=
 ⟨h.aHq,fun _ hx=>(aPS.mp hx).1.1,
  card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.aaS),fun _ hx=>(aPS.mp hx).2⟩
theorem coprime:IsRelPrime (toE D) (toE H):=
 h.aPw.coprime (fun _ hx=>(aPS.mp hx).1.2)
theorem tJ7(g:Concrete k f y)(hr:Seed f y R)(hw:W.aEg):
  W.tJ3 H.totalDegree (index H)≤(agI f y D H).card:=by
 unfold aEl.tJ3
 split
 · rename_i ht
   obtain⟨rfl,hb,hi⟩:=ht
   obtain⟨Q,hQ⟩:=h.joint
   let U:=D*Q
   have hR:R=H*U:=by rw[hQ];unfold U;ac_rfl
   have hU:U≠0:=right_ne_zero_of_mul (hR ▸ hr.ne:H*U≠0)
   have hd:U.totalDegree≤1:=by
    have hdeg:=hr.degree
    rw[hR,totalDegree_mul_of_isDomain h.prime.ne_zero hU] at hdeg
    omega
   have hu:index U≤3:=(aGb U).trans (by omega)
   have hsmall (G) (hg:Atom U G):
     (aPx y f.aaR G).card≤aEl.tJ2.agx (index G):=by
    have hg':Atom R G:=⟨hg.prime,hg.divides.trans (by rw[hR];exact dvd_mul_left ..),hg.positive⟩
    have hbg:G.totalDegree=1:=le_antisymm
     ((aFU hU hg.divides).trans hd) hg.degree_pos
    have hig:=(aGa hU hg.divides).trans hu
    by_contra! hn
    have hiG:Incidence f y (toE G) G.totalDegree (index G) (aPx y f.aaR G):=
     ⟨hg.aHq,filter_subset _ _,card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hn),
      fun _ hz=>(mem_filter.mp hz).2⟩
    have hF:=hw.full g (hg'.box hr) Dp hiG hg.positive
     (by rw[hbg];decide) (by change index G+0≤40;omega) hn.le
    have hi3:index G=3:=le_antisymm hig hF.low
    have hc:=hF.aCm (v:=1) (m:=1) g (hg'.short hr) hi3
     Dp Dp Dp (by omega) Dp
     (le_refl _) (fun _ hh=>False.elim (by omega))
    apply hn.not_ge
    apply Nat.cast_le (α:=ℚ) |>.mp
    apply hc.trans
    rw[hbg,hi3]
    decide+kernel
   have hc:=aNp aEl.tJ2 hU g.jets.values hsmall
   have hp:=aEl.tJ2.aE6 hu
   have hcov:f.aaR⊆agI f y D H ∪ aPx y f.aaR U:=by
    intro x hx
    have hv:=hr.afN x hx
    rw[hR,map_mul,map_mul] at hv
    by_cases hz:eval (y x) (toE U)=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hz⟩)
    have hD:eval (y x) (toE D)≠0:=by
     intro he
     exact hz (by unfold U;rw[map_mul,map_mul,he,zero_mul])
    exact mem_union_left _ (aPS.mpr ⟨⟨hx,hD⟩,(mul_eq_zero.mp hv).resolve_right hz⟩)
   have ht:=(card_le_card hcov).trans (card_union_le ..)
   rw[←hr.count] at ht
   change _≤749700000000000 at hp
   rcases hi with hi|hi<;>rw[hi]<;>omega
 exact h.aaS.le
theorem focus(g:Concrete k f y)(hr:Seed f y R)(hw:W.aEg)
  (hd:asc f y R D W):
  Rich f y R H (W.agx (index H))∧H.totalDegree≤W.limit (index H):=by
 have hx:=(aFU hr.ne h.joint).trans hr.degree
 have ht:=(aGa hr.ne h.joint).trans hr.order
 have hn:=ne_zero_of_dvd_ne_zero hr.ne hd.divides
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
 rw[aGc hn h.prime.ne_zero] at ht
 have hb:=hd.aE7.degree
 have hu:=hd.aE7.index
 rw[ajn] at hb
 rw[ajo] at hu
 obtain⟨hf,_,hl⟩:=hw.focus g h.aPw hd.aE7
  (fun _ hx=>(aPS.mp hx).1.2) h.positive (by omega) (by omega)
  (h.toAtom.box hr) Dp (h.tJ7 g hr hw)
 have he:=aPU f y D H
 exact⟨⟨h.toAtom,⟨⟨h.aHq,filter_subset _ _,hf.nonempty.mono he,
  fun _ hz=>(mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
  h.aaS.trans_le (card_le_card he)⟩,hl⟩
end aPg
namespace Rich
variable(h:Rich f y R H n)
include h
theorem aE7(g:Setup f y){z:ℕ}(ho:Offset H.totalDegree (index H) n z):
  aB4 (toE H) f.aaR y 148213 63000 H.totalDegree (index H) z:=by
 apply h.full.aE7 g
 exact lt_of_lt_of_le ho (mul_le_mul_of_nonneg_left
  (sub_le_sub (Nat.cast_le.mpr h.aaS.le) le_rfl) (by positivity))
theorem aK5(g:Setup f y)(hb:W.r≤H.totalDegree)(hu:W.t≤ index H)
  (ho:Offset H.totalDegree (index H) n W.z):asc f y R H W:=
 ⟨h.divides,(h.aE7 g ho).narrow le_rfl le_rfl hb hu le_rfl⟩
end Rich
end
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def target:ℕ:=10000000000000000
theorem Seed.retry(h:Seed f y R)(g:Setup f y)(hd:D∣R)
  (hl:(akt f y D).card+99+W.agx (40-index D)<target):
  ∃H,aPg f y R D H W:=by
 apply h.search g hd
 have he:=aPW f y D
 rw[←h.count] at he
 unfold target at hl
 omega
theorem asc.one(f:Family)(y:K→ Coord→E)
  (R:MvPolynomial Coord (Polynomial k))(h₁:W.r=0)(h₂:W.t=0):
  asc f y R 1 W:=by
 refine⟨one_dvd _,?_⟩
 rw[map_one,h₁,h₂]
 exact aB4.none ..
theorem aPg.aK5{V:aEl}
  (h:aPg f y R D H W)
  (g:Setup f y)(hD:Rich f y R D n)(hH:Rich f y R H m)
  (hb:V.r≤D.totalDegree+H.totalDegree)(hu:V.t≤ index D+index H)
  (ho:Offset D.totalDegree (index D) n V.z)
  (he:Offset H.totalDegree (index H) m V.z):
  asc f y R (D*H) V:=by
 refine⟨h.joint,?_⟩
 rw[map_mul]
 exact((hD.aE7 g ho).two (hH.aE7 g he) h.coprime).narrow le_rfl le_rfl hb hu le_rfl
theorem Seed.aPN{V:aEl}
  (hr:Seed f y R)(g:Setup f y)
  (h:aPg f y R D H W)(hD:Rich f y R D n)
  (hl:(akt f y D).card≤ i)(hh:(akt f y H).card≤j)
  (he:i+j+99+V.agx (40-index D-index H)<target):
  ∃G,aPg f y R (D*H) G V:=by
 apply hr.retry g h.joint
 rw[akt,aPy,aGc hD.prime.ne_zero h.prime.ne_zero,←Nat.sub_sub]
 have hb:=(card_union_le (akt f y D) (akt f y H)).trans (Nat.add_le_add hl hh)
 unfold akt at hb
 omega
end
end ce2.Raw
end
