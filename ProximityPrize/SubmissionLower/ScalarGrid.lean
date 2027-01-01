import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.Slateord7_3
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.BevelPoint
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.Arc014
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.BevelInterpolation
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem ListOldPoint.orbit(h:ListOldPoint k φ δ₀ P Q)
  (hf:Fresh k F E H)(he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hR:newPoint E H P Q R=0)(hs:φ (pderiv 3 R)≠0):
  Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ:=by
 let g:=newPoint E H P Q
 have hp:g (pderiv 3 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (scalarMotion d R).D≠0:=by
  change g (pderiv 3 R*pderiv 3 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g ((scalarMotion d R).v i)=g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
   rw[scalar_next _ _ i hi,map_mul]
   congr 1
   unfold g
   rw[newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
   exact Function.iterate_succ_apply' _ _ _
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
structure ListFixedPair(δ:Derivation ℤ H H) (b:f.Basis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 capA:A.natDegree≤y+b.d
 capB:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:coeffDer δ A=0
 right:coeffDer δ B=0
theorem ListReconstruction.mapped_pair(h:ListReconstruction φ b ι u M d n s)
  (hd:NaturalDeriv F δ):
  ListFixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (lifted H)
 have ha:(h.A.map (lifted H)).natDegree=h.pair_list.A.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
 have hb:(h.B.map (lifted H)).natDegree=h.pair_list.B.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair_list.capA,by rw[hb];exact h.pair_list.capB,
  by rw[ha,hb];exact h.pair_list.full,
  coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem ListFixedPair.candidate(h:ListFixedPair δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a)
  (hn:0<n)
  (he:eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)):
  ∃p:ListProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B:=by
 let T:=taylorAlgHom (baseMap ψ u)
 have hd:δ (baseMap ψ u)=1:=by
  have h':δ (baseMap ψ u)=baseMap ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
  by rw[hT];exact h.capB,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:coeffDer δ P=0):
   Horizontal δ (n-1) (T P):=by
  apply Horizontal.of_zero
  change sweep δ (taylor _ P)=0
  rw[translate_sweep hd,hP,map_zero]
 have hh:=((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[Motion.flow];exact hm) hn
 have hc':=hh.extend_order
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (baseMap ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.S
 simp only[ht,Motion.flow,hP,hQ,hR,hS]
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
structure ListContinued(ψ:MvPolynomial Coord E →+* H) (b:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 moving:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a
 fresh:∀i,nodeAt ι u i≠0
 pair:∃p:ListProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B
theorem ListContinued.block [Infinite E] (g : ListContinued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by clear * - hk hx hn; omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
theorem ListContinued.singular (g : ListContinued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check_list d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by clear * - hy hn; omega : 0<n)
  exact (hh.presents.square_zero (by clear * - hy hn hd; omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem ListReconstruction.fresh_value
  (g:ListReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))):=by
 rw[base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem ListReconstruction.continued
  (g:ListReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠baseMap θ.toRingHom a:=by
  intro hh
  apply g.moving a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
  (g.fresh_value h hc hi hQ hθ)⟩
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
local notation "β₀" => algebraMap E H
theorem ListReconstruction.ratio(g:ListReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.moving
 rw[base_is] at hm
 unfold num den Duo.mixP Duo.mixQ at hh
 simp only[map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
 exact aff_ratio _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
variable{e a:ℚ}
theorem ListReconstruction.rank[Infinite E](g:ListReconstruction φ b ι (ν Polynomial.X) M d n r.x)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈tableSpace k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact cap_from_increment (k:=l) (D:=51000*s) (by positivity) hi' hh he ha
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
def ListShortEq(k:Type)[Field k][Algebra (Polynomial k) E]
  (R:MvPolynomial Coord E):Prop:=
 ∃(S:MvPolynomial Coord (Polynomial k)) (N g:ℕ),
  ListSheet Fin.val N g S∧g+N*102332<2130706433 ∧
  R=MvPolynomial.map (algebraMap (Polynomial k) E) S
variable[Algebra k F][Algebra E H]
theorem ListOldPoint.extend(h:ListOldPoint k φ δ₀ P Q)(hf:Fresh k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:ListShortEq k R):
  R∈RingHom.ker (newPoint E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end
end
end Aster71
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71
section
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
structure ListSites(f:ListFamily) (P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset K)(u:K→σ→E)(F:I→MvPolynomial σ E):Prop where
 labels:T⊆f.labels
 entry:∀i,F i∈V
 generate:∀z∈T,∀c:Finset I,102333≤c.card →
  forms V≤P⊔siteIdeal F c⊔thick (u z) 1*forms V
 dead:∀z∈T,∀i∈f.misses z,F i∈P⊔thick (u z) 1*forms V
 point:∀z∈T,∃l U,U≤V ∧
  LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
theorem ListFamily.many_misses(hz:z∈f.labels)(hy:y∈f.labels)(hn:y≠z)
  (b:Finset I)(hb:b⊆f.hits z)(he:b.card=159810):
  26635≤(b ∩ f.misses y).card:=by
 have hu:b ∩ f.hits y⊆f.hits z ∩ f.hits y:=inter_subset_inter hb (Subset.refl _)
 have hh:=(card_le_card hu).trans (f.pair_hits hz hy hn.symm)
 have ha:=card_inter_add_card_sdiff b (f.hits y)
 rw[ListFamily.misses,←sdiff_eq_inter_compl]
 omega
theorem ListFamily.large_set(f:ListFamily)(z:K)(c:Finset I)(hc:c⊆f.hits z)
  (hs:(f.hits z).card<c.card+159810):102333≤(c ∪ f.misses z).card:=by
 have hd:Disjoint c (f.hits z)ᶜ:=Finset.disjoint_left.mpr fun _ hi hi'=>
  mem_compl.mp hi' (hc hi)
 rw[ListFamily.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
 omega
theorem ListSites.separate(h:ListSites f P V T u F):
  ∃L:ℕ,∀t n:ℕ,7*t+L≤n→ Separates P (forms V^n) (V^n) T u t:=by
 apply Layered.separate
 intro z hz
 obtain⟨l,U,hu,hg⟩:=h.point z hz
 obtain⟨n,hn⟩:∃n:ℕ,n=159810:=⟨_,rfl⟩
 obtain⟨t,ht⟩:∃t:ℕ,t=26635:=⟨_,rfl⟩
 refine⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
 · rw[←hn]
   exact picks_sub h.entry (f.hits z) n
 · rw[←hn]
   exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs=>
    omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa[←hn]))) (h.dead z hz)
 · intro y hy h'
   rw[←hn,←ht,lands,thick_eq_pow]
   exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
    (fun b hb he=>by
     rw[ht]
     exact ListFamily.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))
end
section
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
section
variable(h:LocalData P x p q w L H n)
include h
end
variable{ρ:K →+* E}{v:E}
theorem local_dead_list
  (h:LocalData P x p q (translate ρ v (f.g z)) L H n)
  (i:I)(hi:i∈f.misses z)
  (hc:gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  gridValue ρ v q i∈P⊔thick x 1*forms (pool p q):=by
 let a:=ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
 have ha:a≠0:=sub_ne_zero.mpr fun h'=>
  f.mem_misses.mp hi (ρ.injective h'.symm)
 have he:=eval_in_ideal h.inside (nodeAt ρ v i)
 rw[wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
 have hh:gridValue ρ v q i*MvPolynomial.C a∈P⊔thick x 1*forms (pool p q):=by
  have ht:=sub_mem he (Ideal.mem_sup_left hc)
  simp only[gridValue,nodeAt] at ht ⊢
  unfold a
  rw[map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
  rwa[sub_sub_sub_cancel_left] at ht
 have hu:=Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
 rwa[mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem local_sites_list(ht:T⊆f.labels)
  (hh:∀z∈T,∃L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
  (hc:∀i,gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  ListSites f P (pool p q) T u (gridValue ρ v q):=by
 refine⟨ht,fun i=>eval_in_space (pool_right p q) _,?_,?_,?_⟩
 · intro z hz c hc
   obtain⟨L,H,h⟩:=hh z hz
   have hd:q.natDegree<c.card:=lt_of_le_of_lt h.small hc
   exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
 · intro z hz i hi
   obtain⟨L,H,h⟩:=hh z hz
   exact local_dead_list h i hi (hc i)
 · intro z hz
   obtain⟨L,H,h⟩:=hh z hz
   exact h.point
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:Motion E σ}{d:Derivation ℤ E E}
theorem at_regular_list(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:CoveredRows (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤233408)(hq:q.natDegree≤102332)(hw':w.natDegree≤131075)
  (hn:233408<n):
  LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n:=by
 refine⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi=>
  cleared_convolution hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤131075:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (show 233408<n by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
namespace ListReconstruction
variable(r:ListReconstruction π b ρ v M d n s)
def tp:=taylor (baseMap π v) r.num
def tq:=taylor (baseMap π v) r.den
theorem shifted_contact:
  Polynomial.X^n∣r.tp-r.tq*unwind π M.D (M.flow d) n:=by
 let U:=unwind π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair_list.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair_list.A+row π ρ v U b.R b.S*r.pair_list.B):=by
  simp only[tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair_list.contact _
theorem shifted_grid(i:I):
  eval (baseMap π (nodeAt ρ v i)) r.tp =
   eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
 change eval (((baseMap π).comp ρ) (P1.node i)) _ =
  eval (((baseMap π).comp ρ) (P1.node i)) _*((baseMap π).comp ρ) (f.r i)
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem lifted_contact(h:LiftsPair π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem lifted_grid(h:LiftsPair π p q r.tp r.tq c₀)(i:I):
  gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
  c₀*eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i))=0
 rw[r.shifted_grid,mul_assoc,sub_self]
theorem sites{a₀:Fin 4}(h:LiftsPair π p q r.tp r.tq c₀)
  (hjet:ListJetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤36798)(hn:233408<n):
  ListSites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q):=by
 have hphy:=r.physical hjet.constant hjet.unit hjet.fresh (by omega:0<n) hs
 have hp:p.natDegree≤233408:=h.psize.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.qsize.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply local_sites_list (n:=n) hjet.inside _ (r.lifted_grid h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤131075:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (f.degree (hjet.inside hz))
 exact⟨_,_,at_regular_list (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩
end ListReconstruction
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}
theorem ListSites.cover(h:ListSites f (RingHom.ker θ.toRingHom) V T u F)
  (h0:∃p∈V,θ p≠0)
  (hc:c₀≠0)(hw:∀p∈V,c₀*θ p∈tableSpace E A₀ B₀):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀):=by
 obtain⟨l,hl⟩:=h.separate
 refine⟨l,fun t n hn=> ?_⟩
 let L:=(LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
 have hk:LinearMap.ker L≤(RingHom.ker θ.toRingHom).restrictScalars E:=by
  intro p hp
  change c₀^n*θ p=0 at hp
  exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
 have hr:FiniteDimensional E ↥(tableSpace E A₀ B₀^n:Submodule E G):=
  Fresh.table_finite _ _ _ _
 obtain⟨W,hW,hb,hh⟩:=(hl t n hn).smaller hk (powered_image θ c₀ hw n)
 refine⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
 obtain⟨p,hp,he⟩:=h0
 intro h'
 exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
  (h' (Ideal.pow_mem_pow (forms_mem hp) _)))
namespace ListReconstruction
variable(r:ListReconstruction θ.toRingHom b ρ v M d n s)
theorem lifted_span(h:LiftsPair θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈pool p q,c₀⁻¹*θ g∈tableSpace E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change pool p q≤(tableSpace E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.mixP,base_is]
   exact mix_in_table _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.mixQ,base_is]
   exact mix_in_table _ _ _ _ _ _ _
theorem cover_theta(hjet:ListJetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤36798)(hn:233408<n):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.lifts_pair r.tp r.tq
 apply(r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
 refine⟨q.coeff 0,pool_right p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))
end ListReconstruction
end
section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem ListReconstruction.covered(r:ListReconstruction π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,baseMap π (κ c)=algebraMap k₀ G c)
  (hjet:ListJetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤36798)(hn:233408<n):
  Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(baseMap π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact ListReconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
variable(G:Graph E)
theorem jet_list(h:ListJetData f ι u d j T 3 n):ListJetData f ι u d (G.point ∘ j) T 2 n:=by
 refine⟨h.constant,h.unit,h.char,h.fresh,h.inside,h.values,h.init,fun z hz i hi=> ?_⟩
 fin_cases i
 · exact h.aligned _ hz 0 (by decide)
 · exact h.aligned _ hz 1 (by decide)
 · contradiction
 · contradiction
end Graph
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem ListReconstruction.graph_old(g:ListReconstruction φ b ι (ν Polynomial.X)
  (G.motion d) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤36798):
  ListOldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:baseMap (Graph.jets φ g.deriv)=baseMap φ:=
  RingHom.ext fun c=>Graph.jet_C c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.graph_jet g.orbit (by decide)
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.physical hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.jet_X]
theorem ListReconstruction.graph_rank
  (g:ListReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.motion d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':ListShortEq k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ₀:=newPoint E H g.num g.den
 let θ:=θ₀.comp G.changeLast
 have hp:0<n:=by clear * - hn hn'; omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.graph_old hd hc hι hf hp hr.bounds.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.changeLast R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.law_jet g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.pd_law,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.motion d) d δ:=
  Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.motion d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0))=_
  rw[G.change_X,ite_eq_right (by decide),newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.changeLast G.eqn)=0
 rw[G.change_eqn,map_mul,hgen,mul_zero]
end
end Aster71
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}
theorem Bounded.test_list[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤18)
  (h₀:2000000<p)
  (hh:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:ListJetData f ι u d j T i n)
  (hm:∀z∈T,(G.motion d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.motion d).check_list d basis ι u n r.x∉I):
  Tangent ((G.motion d).differential d) P ∧
   (G.motion d).check_list d basis ι u n r.x∈P:=by
 have h₁:(G.motion d).Small B.S s:=by rw[hB];exact h.ordinary d
 have h₂:(G.motion d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.singular_graph_list hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 (by decide)⟩
 have hq:=base_dim hh.prime hh.dim_eq hG (by rwa[G.pd_eqn])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=prime_surface hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.bounds
 by_cases hdeg:q.totalDegree≤31500
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have hcost:Tariff B s v (Projection.lower E q) 63000:=by
    have hb:(Projection.lower E q).totalDegree≤31500:=(totalDegree_rename_le _ _).trans hdeg
    constructor
    · rw[hB]
      exact(weight_ordinary (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(weight_ordinary (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by clear * - hb; omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) (by decide) (by clear * - hg; omega)
   intro z hz
   exact(Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.transverse hh.prime hG hu he ((h.ordinary d).check_list _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤36798*36798+2*36798:=
  (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul hx' hx') (Nat.mul_le_mul_left _ hx'))
 have hmax:=Nat.mul_le_mul hn' hs
 clear * - hdeg hmax; omega
end Graph
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem ListJetData.assemble
  (h:ListJetData f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.check_list d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (ListReconstruction φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.pair_list (b:=b) h.constant h.unit
  h.char h.fresh hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩
theorem graph_load_list(hb:PhysicalBase k d ι n)
  (g:ListReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (h:ListJetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.motion d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤4)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':ListShortEq k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)):=by
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (G.motion d) g.deriv (j₀ z):=
  fun z hz=>Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.bounds.2.2.1
 have hg:=g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hv':=hx.pos
 have ht:=hx.wide
 have hw (i:Coord) (hi:i≠0):1≤three v₀ i:=by
  fin_cases i
  · contradiction
  · exact le_rfl
  · exact(by decide:1≤2)
  · exact hv'
 have hk:=g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by clear * - hn hx'; omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith only [hl])
  (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine graph_load_aux hx.pos hv hl h₂ ?_ hc
   refine Box.grow_coeff (by split<;>decide) ?_ ?_ hm
   · intro i
     apply le_trans _ ha
     rw[hB]
     exact Nat.mul_le_mul (by split<;>decide) (by fin_cases i<;>simp[four]<;>omega)
   · intro i
     apply le_trans _ hb'
     rw[hV]
     fin_cases i<;>simp[three]<;>split_ifs<;>omega
 intro z hz
 have hsep:MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn)≠0:=by
  rw[G.pd_eqn];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact regular_two hp hm (hs z hz) hG hsep
 exact⟨0,regular_three (hs z hz) hG hsep⟩
end
section
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
def singlePrice(r:ListRate)(m:ℕ):=
 if m=2 then ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)*((↑(max 64000 r.surface:ℕ):ℚ)/2)
 else ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m
theorem price_ge_list(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤ singlePrice r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
 unfold singlePrice
 split
 · rename_i he
   rw[he,pow_two,←mul_assoc]
   have hs:(64000:ℚ)≤ ↑(max 64000 r.surface:ℕ):=by exact_mod_cast le_max_left _ _
   gcongr<;>first | assumption | linarith
 exact mul_le_mul (by linarith only [hc]) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)
theorem one_le_price_list(hr:r.Valid b.d)(m:ℕ):1≤ singlePrice r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (price_ge_list hr m)
structure ListBoard(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:ListFamily}(b:f.Basis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:ListRate)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 physical:PhysicalBase k d ι n
 jet:ListJetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 bounds:G.Bounded s v
 deg:s≤18
 index:v≤4
 horiz:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.motion d).Regular d (j z)
 sites:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:ListShortEq k G.law
namespace ListBoard
variable(h:ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.motion d).Small B₀.S s:=by rw[h.horiz];exact h.bounds.ordinary d
theorem second:(G.motion d).Small B₀.T v₀:=by rw[h.vert];exact h.bounds.index d
theorem length:2*r.x≤n:=by
 have hn:=h.physical.length
 have hx:=h.rate.bounds.2.2.1
 omega
theorem curve:
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.motion d).onCurve_list h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.bounds
 have ht:=h.physical.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.motion d).flow d 0)) (T:Set K):=
  by simpa only[Motion.flow,eval_X,motion] using hJ.values
 have hr:=H.all (I:=Ideal.span {R}) h.rate (by clear * - hh ht; omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.motion d).differential d) D)
  (hch:(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (singlePrice r m*coeff (B₀.chart E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.motion d).differential d (G.motion d).D-
   (G.motion d).D*(G.motion d).R∈D:=by
  rw[G.diff_denom,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact graph_load_list h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
  hG h.short hs hcut hd hh (price_ge_list h.rate m)
theorem surface[CharP E 2130706433]
  (hf:(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (singlePrice r 1):=by
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 by_cases ht:U.card≤1
 · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[singlePrice,U] using hh
 obtain⟨htan,hch⟩:=h.bounds.test_list h.horiz h.vert h.deg (p:=2130706433) (by decide)
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact prime_second h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end ListBoard
end Graph
end
end Aster71
end
namespace Aster71.Graph
theorem price_max_list{d:ℕ}{r:ListRate}(hr:r.Valid d):
  singlePrice r 2≤522700000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*↑(max 64000 r.surface:ℕ)≤522700000000000:=by
  exact_mod_cast hr.charges.2.2.2.1
 simp only[singlePrice,if_true]
 linarith only[hh]
end Aster71.Graph
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
namespace ListBoard
variable(h:ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (singlePrice r 2*coeff (B₀.chart E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 2))
 by_cases hf:(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.sites (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
   exact prime_first hi hh he
 have hh:=h.surface hf
 obtain⟨hd,hx,_⟩:=h.rate.bounds
 have h':b.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B₀ s v₀ ((G.motion d).check_list d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.check_list _ _ _ _ h' h.length,h.second.check_list _ _ _ _ h' h.length⟩
 have hw:18324<r.x:=by omega
 have hc:=h.rate.charges.1.le.trans (Nat.mul_le_mul_right _ (le_max_right 64000 r.surface))
 generalize hδ:(18324:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.check_list h.regular rfl b hδ hw.le h.length
 have hs:singlePrice r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*singlePrice r 2:=by
  have h₀:singlePrice r 2=singlePrice r 1*((↑(max 64000 r.surface:ℕ):ℚ)/2):=by norm_num[singlePrice]
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price_list h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price_list h.rate 1)) (by decide)
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by clear * - hδ hw; omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤522700000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
 apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (price_max_list h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)
end ListBoard
end Graph
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
open Census
theorem regular_count_list[CharP E 2130706433]
  (hp:PhysicalBase k d ι n)
  (hj:ListJetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤18)(hv:v₀≤4)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:ListShortEq k G.law)
  (h₁:firstCost s v₀≤e)
  (h₂:G.a≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤522700000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold firstCost
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.eval_eqn (he _ hz)) (hd _ hz)
 let B₀:=graphBox s v₀ hb.pos hb.wide
 have hh:Doubled B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:ListBoard k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet_list hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.chart E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.first_cost hR hx).trans h₁
  exact(hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end Graph
end
end Aster71
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71 Aster71.Layers
noncomputable section
namespace Aster71
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem ListReconstruction.plane_old(h:ListReconstruction φ b ι (ν Polynomial.X)
  (planeMotion d R) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤36798)
  (hx:φ (MvPolynomial.X 3)=0):
  PlaneOld k φ h.deriv h.num h.den:=by
 have hg:=h.physical hc' he.var hf hn hs
 refine⟨⟨hg.deriv,hg.left,hg.right,hg.live,hg.value,
  hg.num.trans Dp,hg.den⟩,hc,?_,?_⟩
 · intro c
   have hd:h.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=h.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 intro i
 split
 · subst i
   exact hx
 exact h.orbit.plane_lower i (by omega)
theorem ListReconstruction.plane_rank
  (g:ListReconstruction φ b ι (ν Polynomial.X) (planeMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(planeMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hz:φ (MvPolynomial.X 3)=0)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:ChartBound k (RingHom.ker φ)
   ((planeMotion d R).check_list d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=planePoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.plane_old hd hc hι hf hp hr.bounds.2.2.1 hz
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (planeMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change planePoint E H _ _ (MvPolynomial.X 0)=_
  rw[planePoint_var,ite_eq_right (by decide:(0:Fin 4)≠3)]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure ListPlaneStable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:ListRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(p₀ p₁:ℕ):Prop where
 heavy:Heavy B P S j s v l ((p₁+1:ℚ)/l) p₀
 jets:ListJetData f ι u d j S 2 n
 top:MvPolynomial.X 3∈P
 law:Q∈P
 sep:pderiv 2 Q∉P
 regular:∀z∈S,(planeMotion d Q).Regular d (j z)
 speed₁:(planeMotion d Q).Small B.S s
 speed₂:(planeMotion d Q).Small B.T v
 tangent:Tangent ((planeMotion d Q).differential d) P
 singular:(planeMotion d Q).check_list d basis ι u n r.x∈P
variable{p₀ p₁:ℕ}
theorem ListPlaneStable.reconstruct(h:ListPlaneStable P T basis ι u d j n r B l s v Q p₀ p₁)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤p₁)(ht:l≤p₀):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (ListReconstruction φ basis ι u (planeMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (planeMotion d Q).D≠0:=by
  have h₀:φ (pderiv 2 Q)≠0:=h.sep
  simpa only[planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[plane_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(p₁+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤p₁+1 by omega)
 have h₂:1≤(p₀:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair_list (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
variable{M:Motion E Coord}
theorem Heavy.singular_list(h:Heavy B P T j s v l c r.surface)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:ListJetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.check_list d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B s v (M.check_list d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check_list _ _ _ _ h' hn,hv.check_list _ _ _ _ h' hn⟩
 have ht:=hr.charges.1
 have hw:18324<r.x:=by omega
 generalize hδ:(18324:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.check_list hm h₀ basis hδ hw.le hn)
theorem ListRate.Valid.scalar_ceiling{r:ListRate}{d:ℕ}(h:r.Valid d):
  r.surface≤73300:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩:=h.good
 exact last
end
end Aster71
end
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E:Type} [Field E]{P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E}{s v l r:ℕ}{i:Coord}{w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem scalar_lower [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 25 ≤ s) (hv : 25 ≤ v) (hf : 72000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=9600) (n:=2) (by omega) (by clear * - hv hfd; omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 Dp)
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg
end
section
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
/-- With a linear vertical equation the projection degree controls the
whole surface degree. One interval suffices for all the relevant curves. -/
theorem scalar_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤229)(hm:a≤1*m)(hb:40000≤b)
  (hv:25≤v)(hr:72000≤r)(hx:b≤120000*a):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 refine⟨400000,min m 4000,32000,2500,by omega,by omega,by decide,
  min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith only [ha',hb]
 right
 refine⟨by omega,?_⟩
 rcases le_total m 4000 with h|h
 · rw[min_eq_left h];push_cast;linarith only [ha,hm,hb,hx]
 rw[min_eq_right h];push_cast;linarith only [ha',hx]
theorem scalar_wide[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤1)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤229)
  (hz:40000≤affineDegree P)(hv:25≤v)(hfee:72000≤r)
  (hx:affineDegree P≤120000*affineDegree I)
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤1*p.totalDegree:=by
  apply(sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  scalar_window (affineDegree_pos hi.ne_top) ha hbound hz hv hfee hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by clear * - hdg' hk; omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by clear * - hn hdg; omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) Dp (by clear * - hkj; omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end
end Aster71.Trace
end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem scalar_scale_price(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:45000≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(45000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*45000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
variable{p₀ p₁:ℕ}
theorem ListPlaneStable.scalar_closed(h:ListPlaneStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀ p₁)
  (hc:95000≤p₁)(ht:45000≤p₀)(hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤45000)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((planeMotion d R).check_list d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by clear * - hc hl h3; omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (planeMotion d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply point_le
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.heavy.sites z hz _ h.top)
    rw[offset,hx,map_zero,sub_zero]
    exact hA h.top
  exact he i (g.orbit.plane_lower i (by omega))
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by clear * - hn hn'; omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.plane_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.top h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.top
  simp
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by clear * - hl hl' hq; omega
 apply scalar_scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by clear * - hl hl' hq; omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
theorem Trace.scalar_curve{budget:ℕ}(h:Trace B₀ D T j₀ l s v₀ budget)(hfee:72000≤budget)
  (hjet:ListJetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (htop:MvPolynomial.X 3∈D)(hlaw:R∈D)(hsep:pderiv 2 R∉D)
  (hreg:∀z∈T,(planeMotion d R).Regular d (j₀ z))
  (hsp:(planeMotion d R).Small B₀.T v₀)
  (htan:Tangent ((planeMotion d R).differential d) D)
  (hsing:(planeMotion d R).check_list d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((planeMotion d R).check_list d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (planeMotion d R).D≠0:=by
  have h₀:φ (pderiv 2 R)≠0:=hsep
  simpa only[planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[plane_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤budget from
   (Nat.mul_le_mul_right l ht).trans (by clear * - hfee hl h3 hl'; omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair_list (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:ListReconstruction φ b ι (ν Polynomial.X) (planeMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (planeMotion d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply point_le
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.sites z hz _ htop)
    rw[offset,hx,map_zero,sub_zero]
    exact hA htop
  exact he i (g.orbit.plane_lower i (by clear * - hi; omega))
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.plane_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv htop hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) htop ?_ hS hA (hV z hz)
  simp
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by clear * - hl hl' hw; omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by clear * - hl hl' hw; omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hc:(135:ℚ)≤budget:=by exact_mod_cast (show 135≤budget by omega)
 linarith only[mul_le_mul_of_nonneg_right hc (show 0≤L*(w:ℚ) by positivity)]
variable{U:MvPolynomial Coord E}
open Trace in
theorem Trace.scalar_fit[CharP E 2130706433]{c₀:ℕ}(h:Trace B₀ D T j₀ l s v₀ c₀)
  {i:Coord}(hjet:ListJetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤73300)
  (hs:v₀≤ s)(hv:25≤v₀)(hq:73650≤c₀∧c₀≤90000)
  (hs':73300*s≤(c₀-73300)*120000)
  (hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤229)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤1)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check_list d b ι u n r.x∉G):
  M.check_list d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check_list d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check_list _ _ _ _ h' hn,h₂.check_list _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18324:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;clear * - hx hx' hδ; omega
 have hlen:(c₀-73300)*t<2130706433:=by
  have ht₀:t≤36798:=by unfold t;clear * - hx hx' hδ; omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-73300≤17000 by clear * - hq ht' ht₀; omega) ht₀) Dp
 have hw:r.wt b.d≤73300*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((c₀-73300)*t) H:=
  h.still hfee ht' (by
   have he:73300*t+(c₀-73300)*t=t*c₀:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 73300≤c₀ by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.check_list hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(c₀-73300)*t:=Nat.mul_pos (by clear * - hs hv hs'; omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.scalar_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(120000:ℚ)*affineDegree G
 · exact h.scalar_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hv (by omega) hmid hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(c₀-73300)*t*120000:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 73300 s,Nat.mul_right_comm (c₀-73300) (120000)] at hbudget
   exact hbudget))
 calc
  _≤(((c₀-73300)*t*120000:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((c₀-73300)*t:ℕ):ℚ)*((120000:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)
def Trace.scalarFee(_s _v:ℕ):ℕ:=73650
end Aster71
end
namespace Scalar7109.Layers
export Aster71.Layers (debit Stage roomAt strength charge charge_nonneg renormalize vRate sRate originRate costH costM Gauge gauge Tested Margin center density row occupancy powers gross premium basic premium_pos)
end Scalar7109.Layers
noncomputable section
namespace Scalar7109.Layers
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{N:ℕ}{h k c Z₀ d:ℚ}
def bill(h k c Z₀ d:ℚ)(N e:ℕ):=
 ∑i∈range N,row h k c Z₀ d N e i
def sheets(B:Box Coord)(l b u a w r t z:ℕ)(ε f:ℚ)(X₀ N e:ℕ):=
 bill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
  (center B l b u a w r t z ε) (density f X₀) N e
theorem triangle_bound(h k c Z₀ d:ℚ)(N:ℕ)(S:Finset J)(e:J→ℕ):
  (∑j∈range N, ∑i∈range (j+1), ∑x∈S,cell h k c Z₀ d (e x) i (j+1)) ≤
   ∑x∈S,bill h k c Z₀ d N (e x):=by
 refine(triangle (fun i j=> ∑x∈S,cell h k c Z₀ d (e x) i j)
  (fun i j=>sum_nonneg fun _ _=>cell_pos ..) N).trans_eq ?_
 unfold bill row
 conv_rhs=>rw[sum_comm]
 exact sum_congr rfl (fun i _=>sum_comm)
end
section
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
section
theorem bill_centered(he:1≤e)(hc:0≤c)(hd:0<d)
  (hh:0<h)(hk:0<k+c)(z:ℚ)(N:ℕ):
  bill h k c z d N e ≤
   ((e:ℚ)-1)*premium h z (k+c) N+basic h z (k+c) (c+d) N*(c+d)/(c+e*d):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>row_centered he hc hd h k z N i)).trans_eq ?_
 simp only[sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
 rw[moment hk]
 unfold basic gross premium
 rw[show(∑i∈range N,fourth (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
 generalize powers z (k+c) N 3=x₁
 generalize powers z (k+c) N 4=x₂
 generalize powers (z-(c+d)/2) (k+c) N 4=x₃
 have hq':0<c+d:=by positivity
 field_simp
theorem bill_split(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N:ℕ):
  bill h k c z d N e ≤
   gross h z (k+c) N/c-e*d*gross h z (k+e*c) N/(c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>row_split he hc hd hh k z N i)).trans_eq ?_
 rw[sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
 unfold gross
 rw[show(∑i∈range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
   show(∑i∈range N,fourth (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
 generalize powers z (k+c) N 4=x₁
 generalize powers z (k+e*c) N 4=x₂
 field_simp
end
section
def Bound(h k c z d:ℚ)(N m:ℕ)(a t:ℚ):=
 0≤t∧ ∀e:ℕ,1≤e→e≤ m→ bill h k c z d N e≤a+((e:ℚ)-1)*e*t
theorem centered_bound(hc:0≤c)(hd:0<d)(hh:0<h)(hk:0<k+c)
  (ht:0≤t)
  (hp:premium h z (k+c) N≤t ∨
   (premium h z (k+c) N)^2*(c+d)≤4*basic h z (k+c) (c+d) N*t*d)(m:ℕ):
  Bound h k c z d N m (basic h z (k+c) (c+d) N) t:=by
 refine⟨ht,fun e he _=> ?_⟩
 exact(bill_centered he hc hd hh hk z N).trans (excess_bound hc hd
  (by exact_mod_cast he) ht (div_nonneg (gross_pos ..) (by positivity)) hp)
end
section
theorem split_bound{l:ℕ}(hc:0<c)(hd:0<d)(hh:0<h)
  (hm:2≤ m)(ht:0≤t)
  (hs:∀e:ℕ,2≤e→e< m →
   d*(gross h z (k+c) N/(c+d)-e*gross h z (k+e*c) N/(c+e*d))≤t*c*e*((e:ℚ)-1))
  (hb:m≤l →
   d*(gross h z (k+c) N-gross h z (k+m*c) N)≤t*c*(c+d)*m*((m:ℚ)-1)):
  Bound h k c z d N l (gross h z (k+c) N/(c+d)) t:=by
 refine⟨ht,fun e he hl=>(bill_split he hc hd hh k z N).trans
  (split_price hc hd (by exact_mod_cast he) ?_)⟩
 rcases lt_or_ge e m with hem|hem
 · by_cases he':2≤e
   · exact hs e he' hem
   have he':e=1:=by omega
   simp[he']
 exact gross_tail hc hd (by exact_mod_cast (show 1< m from hm))
  (by exact_mod_cast hem) ht (hb (hem.trans hl))
end
section
variable{A κ σ:ℚ}
def Valid(h k c z d:ℚ)(N m:ℕ)(A κ σ:ℚ):Prop:=
 ∀{J:Type} (S:Finset J) (w:J→ℕ),S.Nonempty →
  (∀x∈S,1≤w x∧w x≤ m) →
  d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ →
  (S.card:ℚ)*A+(∑x∈S,bill h k c z d N (w x))<(S.card:ℚ)*σ
theorem Bound.valid(hb:Bound h k c z d N m a t)
  (hd:0<d)(ht:A+a+κ*t/d<σ):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have hl:=sum_le_sum (s:=S) (fun x hx=>hb.2 _ (hw x hx).1 (hw x hx).2)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
 have h₀:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 have hu:=mul_le_mul_of_nonneg_right hbudget hb.1
 have h₁:(∑x∈S,((w x:ℚ)-1)*w x)*t≤S.card*(κ*t/d):=by
  rw[←mul_div_assoc,le_div_iff₀ hd]
  linarith only[hu]
 linarith only[hl,h₁,mul_lt_mul_of_pos_left ht h₀]
theorem strict_blend(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hr:r<z)(ht:t<z):p*r+q*t<z:=by
 have he:=congrArg (fun y=>y*z) hs
 rcases hp.eq_or_lt with hh|hh
 · subst p
   simp only[zero_add] at hs
   simpa[hs] using ht
 linarith only[he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]
variable{h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂:ℚ}
theorem bill_blend(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (d:ℚ)(N e:ℕ):
  bill h k c z d N e≤p*bill h₁ k₁ c₁ z₁ d N e+q*bill h₂ k₂ c₂ z₂ d N e:=by
 unfold bill row cell
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun j _=>scaled_chord hp hq hh ha hb eh ?_
 rw[ez,ek,ec]
 linarith only[congrArg (fun y=>y*d*debt (i+j+1) i e) hs]
theorem Valid.blend(h₀:Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
  (h₃:Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (eA:A≤p*A₁+q*A₂):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have h₄:=sum_le_sum (s:=S) (fun x _=>bill_blend hp hq hs hh ha hb eh ek ec ez d N (w x))
 rw[sum_add_distrib,←mul_sum,←mul_sum] at h₄
 have h₅:=strict_blend hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
 linarith only[h₄,h₅,mul_le_mul_of_nonneg_left eA (Nat.cast_nonneg S.card)]
end
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}
structure Supply(T:Finset J) (y:J→ Coord→E) (a w N:ℕ)
  (P:ℕ→MvPolynomial Coord E→ Prop)(σ:ℚ) where
 spaces:ℕ→ Submodule E (MvPolynomial Coord E)
 proper:∀j<N,Stage T y a w (j+1) (spaces j)
 rows:∀j<N,spaces j≤Submodule.span E {F | P (j+1) F}
 lower:σ≤((∑j∈range N,finrank E (spaces j):ℕ):ℚ)
namespace Supply
variable(h:Supply T y a w N P σ)
include h
theorem extra(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hc:IsRelPrime D H)
  (hs:(occupancy a w b u r t z N:ℚ)<σ):
  ∃j<N, ∃F,P (j+1) F∧ ¬H^(j+1)∣F:=by
 by_contra! ht
 have hh (j) (hj:j<N):∀F∈h.spaces j,H^(j+1)∣F:=by
  have hm:Submodule.span E {F | P (j+1) F} ≤
    (Ideal.span {H^(j+1)}).restrictScalars E:=
   Submodule.span_le.mpr (fun F hF=>Ideal.mem_span_singleton.mpr (ht j hj F hF))
  exact fun F hF=>Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
 apply hs.not_ge
 refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=> ?_))
 exact(h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))
theorem layer[Infinite E]
  (hd:Tested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:Margin B b u l a w S.card f κ ε)
  (hh:0<strength B l b u)(hj:j<N):
  (S.card:ℚ)*finrank E (h.spaces j) ≤
   (S.card:ℚ)*roomAt a w b u r t z (j+1) +
   ∑i∈range (j+1), ∑x∈S,
    cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) (e x) i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.room.first,one_weight] at h₁
  rw[hd.model.room.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((h.proper j hj).rank hp hH))
  (Nat.cast_nonneg S.card:(0:ℚ)≤_)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
 exact add_le_add le_rfl (sum_le_sum fun i _=>
  hd.average_bound hm hp (h.proper j hj) hS hD hh i)
theorem account[Infinite E]
  (hd:Tested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:Margin B b u l a w S.card f κ ε)
  (hh:0<strength B l b u):
  (S.card:ℚ)*σ≤(S.card:ℚ)*occupancy a w b u r t z N +
   ∑x∈S,sheets B l b u a w r t z ε f S.card N (e x):=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.layer hd hp hS hD hm hh (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at h₀
 exact(mul_le_mul_of_nonneg_left h.lower (Nat.cast_nonneg _)).trans
  (h₀.trans (add_le_add le_rfl (triangle_bound ..)))
end Supply
end
end Scalar7109.Layers
end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.scalar_rate[CharP E 2130706433]
  (hjet:ListJetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤438)(hprice:73650≤Trace.scalarFee s v₀)
  (hp:G.IsPrime)(hd:dim G=2)(htop:MvPolynomial.X 3∈G)
  (ht:Tangent ((planeMotion d R).differential d) G)
  (h₁:(planeMotion d R).Small B₀.S s)(h₂:(planeMotion d R).Small B₀.T v₀)
  (hreg:∀z∈T,(planeMotion d R).Regular d (j₀ z))
  (hR:R∈G)(hpR:Prime R)(hdeg:R.totalDegree≤229)
  (hRk:ShortEq k R)(hact:active R 2)(hneq:∀z∈T,eval (j₀ z) (pderiv 2 R)≠0)
  (hcheck:(planeMotion d R).check_list d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((Trace.scalarFee s v₀)/(l:ℚ)):=by
 have ho:MvPolynomial.X 3∉Ideal.span {R}:=Census.outside hpR (hact.silent Dp)
 have hg:affineDegree G≤229:=by
  refine(Trace.joint_degree hd hpR hR ho htop).trans ?_
  rw[totalDegree_X,Nat.cast_one,mul_one]
  exact_mod_cast (show R.totalDegree≤229 by omega)
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 2)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.scalarFee s v₀):=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hrd:pderiv 2 R∉D:=fun h'=>hneq y (hY hy)
  (by rw[←aeval_eq_eval];exact h.sites y hy _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hpd:pderiv 3 (MvPolynomial.X (R:=E) 3:MvPolynomial Coord E)∉G:=by
  rw[pderiv_X_self]
  exact hp.one_notMem
 have hcost:73300*s≤(Trace.scalarFee s v₀-73300)*120000:=by
  unfold Trace.scalarFee
  clear * - hs'; omega
 obtain⟨hc,hc'⟩:=h.scalar_fit hj rfl hreg' h₁ h₂ hr (by omega) hr.scalar_ceiling hs hv
  (by unfold Trace.scalarFee;decide) hcost hl hp hd hg hle
  ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
 refine h.scalar_curve (by omega) hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
  ⟨R,hle hR,hact,fun z hz=>hneq _ (hY hz)⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck'
 have hju:=hgen _ (hle hR) hRk
 have hjv:=hgen _ (hle htop) (Plane.short_top k)
 have hjdim:=prime_second hpR hju ho hjv
 by_contra! hdim'
 have hj2:dim J=2:=by omega
 have hjg:J≤G:=by
  intro F hF
  obtain⟨n',q,hq₂,he⟩:=Trace.clear_top (A:=1) (Z₀:=0) (by simp[active]) (by simp[active]) F
  have hshift (I:Ideal (MvPolynomial Coord E)) (hI:MvPolynomial.X 3∈I):q-F∈I:=by
   apply Ideal.Quotient.eq.mp
   simpa using he I (by simpa using hI)
  have hm:=Plane.divisible hjp hj2 hjv hpR hju hact (show q∈J from by
   simpa using J.add_mem (hshift J hjv) hF) hq₂
  have hqg:q∈G:=(Ideal.span_singleton_le_iff_mem _).mpr hR hm
  simpa using G.sub_mem hqg (hshift G htop)
 exact hcheck (hjg hcheck')
end Aster71
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def stripFee(s v:ℕ):ℕ:=
 if v≤ s∧25≤v∧s≤438∧73650≤Trace.scalarFee s v then Trace.scalarFee s v*73300+117717 else 8628773817
theorem stripFee_pos(s v:ℕ):0<stripFee s v:=by
 unfold stripFee
 split<;>omega
theorem plane_strip(hm:Model B₀ R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T i₀ n)
  (hlist:∀ ⦃z⦄,z∈f.labels→(f.g z).natDegree≤131071)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (hz:∀z∈T, ∀i:Coord,i₀< i→j₀ z i=0)
  (hs:Speeds B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤229)(hR:ShortEq k R):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((stripFee s v₀:ℚ)/(6:ℚ)^2):=by
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.ordinary,hm.law.index,ha⟩
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc₀:=hr.bounds.2.2.2.1
 let q:ListFamily:=
  ⟨f.r,f.g,f.labels,f.many,f.mass,fun hz=>(hlist hz).trans Dp,f.inj⟩
 obtain⟨L⟩:=q.basis
 obtain⟨rL,hrL⟩:=ListRate.valid L.range
 have ht:=hrL.bounds.2.2.2.2.2.1
 have hxL:=hrL.bounds.2.2.1
 have hx:=hr.bounds.2.2.1
 have hn:=hd.length
 intro P hP hprime hdim
 let U:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/6
 have hpos:0<(Trace.scalarFee s v₀:ℚ):=by
  exact_mod_cast (show 0<Trace.scalarFee s v₀ by unfold Trace.scalarFee;decide)
 let A:ℚ:=if v₀≤ s∧25≤v₀∧s≤438∧73650≤Trace.scalarFee s v₀ then ((Trace.scalarFee s v₀:ℚ)*73300)/6^2 else C₀*((rL.surface:ℚ)/6)
 have hc':(r.c:ℚ)+1≤117717:=by exact_mod_cast (show r.c+1≤117717 by have:=hr.tight;omega)
 have ha':C₀*(45000/6)≤A:=by
  unfold A
  split
  · rename_i hcost
    have hmin:(73650:ℚ)≤Trace.scalarFee s v₀:=by exact_mod_cast hcost.2.2.2
    unfold C₀
    linarith only[hc',hmin]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
   (by exact_mod_cast (show 45000≤rL.surface by omega)) (by norm_num)) (by unfold C₀;positivity)
 have hent:A+C₀*(1/6)≤(stripFee s v₀:ℚ)/6^2:=by
  unfold stripFee A
  split
  · unfold C₀;push_cast;linarith only[hc']
  have hcap:(rL.surface:ℚ)+1≤73301:=by
   exact_mod_cast (show rL.surface+1≤73301 by have:=hrL.scalar_ceiling;omega)
  have hb':=mul_le_mul hc' hcap (by positivity) (by positivity)
  unfold C₀;push_cast;linarith only[hb']
 have hdirect:A≤(stripFee s v₀:ℚ)/6^2:=le_trans (le_add_of_nonneg_right
  (by unfold C₀;positivity)) hent
 let M:=coeff (B₀.chart E) P 2
 have hm₀:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hu:z∈U):j₀ z∈zeroLocus E P:=(mem_incident.mp hu).2
 have h:=hj.sub hU (le_refl i₀)
 have hc:=((h.curve hl hvar (by omega:b₀<2130706433) hs hb hw hr (by clear * - hβ hn; omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self R)
 rw[←load_incident]
 by_cases hh:Cap (load P U j₀ (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
 have he:Heavy B₀ P U j₀ s v₀ 6 C₀ 45000:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀=>
   hh (cap_mono h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
 have htop (i:Coord) (hi':i₀< i):MvPolynomial.X i∈P:=by
  apply he.contains (hs.ordinary_charge _) (t:=1) Dp
  · rw[totalDegree_X];omega
  intro z hu
  rw[thick_one,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
 have h₃:=htop 3 hi
 have ha₂:active R 2:=fun a ha'=>(ha _ ha').trans (by omega)
 have hi₂:i₀=2:=by
  by_contra hne
  have hh':i₀<2:=by omega
  have hm':=Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
   (by simp[active])
  obtain⟨F,hf⟩:=Ideal.mem_span_singleton.mp hm'
  have hh'':=congrArg (pderiv 2) hf
  rw[pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
 subst i₀
 have hsep:pderiv 2 R∉P:=fun h'=>
  partial_out (active_partial (hl.ordinary.trans_lt (by omega:b₀<2130706433)) hvar)
   (Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ h' (active_pd ha₂))
 let S:=U.filter (fun z=>eval (j₀ z) (pderiv 2 R)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hcap:Cap (load P S j₀ (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B₀ P S j₀ s v₀ 6 C₀ 45000:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀=>
    h' (cap_mono h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have hj':ListJetData q ι (ν Polynomial.X) d j₀ S 2 n:=by
   have j:=h.sub hS le_rfl
   exact⟨j.constant,j.unit,j.char,j.fresh,j.inside,j.values,j.init,j.aligned⟩
  have hreg (z:K) (hu:z∈S):(planeMotion d R).Regular d (j₀ z):=by
   have hm':eval (j₀ z) R=0:=by
    rw[←aeval_eq_eval];exact hv z (hS hu) _ hbase
   have heq:freeze 2 (j₀ z)=j₀ z:=by
    funext i
    unfold freeze
    split
    · rfl
    exact(hz _ (hU (hS hu)) _ (by omega)).symm
   have ha':=(hj'.aligned z hu).regular ha hm' (mem_filter.mp hu).2
   rwa[heq] at ha'
  have h₁:(planeMotion d R).Small B₀.S s:=by
   rw[hs.first];exact hl.first hs.ordinary hb
  have h₂:(planeMotion d R).Small B₀.T v₀:=by
   rw[hs.second];exact hl.second hw
  have htan:=Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
  obtain⟨κ',hι⟩:=hd.inclusion
  have hwidth:6*v₀≤B₀.a:=hs.vertical.trans hm.room.flat.le
  have hneq:(planeMotion d R).check_list d L ι (ν Polynomial.X) n rL.x∉P:=by
   intro hsing
   have hg:ListPlaneStable P S L ι (ν Polynomial.X) d j₀ n rL B₀ 6 s v₀ R 45000 r.c:=
    ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
   refine hg.scalar_closed hc₀ le_rfl hι hd.deriv hd.char hrL (by omega) hd.upper hs.index Dp
    Dp hs.second ?_ hs.vertical hR
    (chart_two hbase hR hm.prime (outside hm.prime (ha.silent Dp)) h₃
     (Or.inl (Plane.short_top k)))
   intro i
   rw[hs.first,mul_one]
   exact hwidth
  apply hneq
  by_cases hsp:v₀≤ s∧25≤v₀∧s≤438∧73650≤Trace.scalarFee s v₀
  · have hc₂:=Trace.scalar_rate hj' hs hι hd.deriv hd.char hrL (by omega) hd.upper Dp
     Dp hwidth hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
     (hm.law.ordinary.trans hdeg) hR ha (fun z hz=>(mem_filter.mp hz).2) hneq
    have hm':((Trace.scalarFee s v₀:ℚ)/(6:ℚ))*(rL.surface/6)≤A:=by
     rw[show A=((Trace.scalarFee s v₀:ℚ)*73300)/6^2 from if_pos hsp]
     linarith only[mul_le_mul_of_nonneg_left
      (show(rL.surface:ℚ)≤73300 by exact_mod_cast hrL.scalar_ceiling) hpos.le]
    have heavy:Heavy B₀ P S j₀ s v₀ 6 ((Trace.scalarFee s v₀:ℚ)/(6:ℚ)) rL.surface:=
     ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,
      by positivity,hc₂,fun h₀=>h' (cap_mono h₀ (fun _=>le_rfl)
       (mul_le_mul_of_nonneg_right hm' hm₀))⟩
    exact heavy.singular_list hrL (by omega) hj' hreg rfl h₁ h₂
  rw[show A=C₀*((rL.surface:ℚ)/6) from if_neg hsp] at h'
  have heavy:Heavy B₀ P S j₀ s v₀ 6 C₀ rL.surface:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
  exact heavy.singular_list hrL (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC Dp le_rfl hprime hdim hsep
  (hl.allowed hs hb hw) (a:=A) hcap
 exact cap_mono he' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)
theorem Model.narrowIndex{j:Coord}
  (hm:Model B₀ R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlist:∀ ⦃z⦄,z∈f.labels→(f.g z).natDegree≤131071)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)(hR:ShortEq k R)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:Speeds B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤229)(hij:i₀<j):
  (T.card:ℚ)≤((stripFee s v₀:ℚ)/(6:ℚ)^2)*mixed B₀.a B₀.b b₀ u₀ 1 j.val:=by
 have hn:=hd.length
 have h₀:=frozen hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.ordinary,hm.law.index,ha⟩
 have hc:=hr.bounds.2.2.2.1
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.Scene R T (freeze i₀ ∘ j₀) (fun _=>1)
   (((stripFee s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by have:=stripFee_pos s v₀;positivity,by positivity⟩
  · intro z hz
    rw[thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · exact plane_strip hm h₀ @hlist hr hd hvar ha hi
     (by intro z _ i hi';simp[freeze,hi'.not_ge]) hs hb hw hdeg hR
  simpa only[Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by clear * - hn hβ; omega) (by omega)
 have hf:MvPolynomial.X j∈B₀.frame E 1 j.val:=by
  rw[B₀.mem_frame,hs.first,hs.second]
  exact⟨WeightCap.var _,WeightCap.var _⟩
 have hout:MvPolynomial.X j∉Ideal.span {R}:=by
  intro hmem
  obtain⟨F,heq⟩:=Ideal.mem_span_singleton.mp hmem
  have hpd:=congrArg (pderiv j) heq
  rw[pderiv_X_self,pderiv_mul,ha.silent hij,zero_mul,zero_add] at hpd
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hpd⟩)
 have hh:=hm.portion_bound hscene hout hf
 simpa[freeze,hij.not_ge] using hh
end Census
end Aster71
end
noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
section
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
open Aster71.Census
open Census
def terms(a w c:ℕ):= ∑g∈range (w/3+1),
 ∑k∈range ((w-3*g)/2+1), ∑j∈range (w-3*g-2*k+1),
  (a+1-(c+(1*g+k+j)))
theorem debit_eq(a w c d:ℕ):
  debit a w c d=if d≤w then terms a (w-d) c else 0:=by
 unfold debit terms
 by_cases hd:d≤w
 · rw[if_pos hd]
   by_cases hc:c≤a
   · rw[if_pos ⟨hc,hd⟩,count_raw (standardS flat_standard) (standardT flat_standard)
      (show 0<3 by decide)]
     unfold raw
     refine sum_congr rfl fun g _=>sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
     clear * - hc; omega
   rw[if_neg (by simp[hc])]
   symm
   refine sum_eq_zero fun g _=>sum_eq_zero fun k _=>sum_eq_zero fun j _=> ?_
   clear * - hc; omega
 simp[hd]
theorem debit_width{c c':ℕ}(h:c≤c')(a w d:ℕ):
  debit a w c' d≤debit a w c d:=by
 rw[debit_eq,debit_eq]
 split_ifs
 · exact sum_le_sum fun _ _=>sum_le_sum fun _ _=>
    sum_le_sum fun _ _=>Nat.sub_le_sub_left (Nat.add_le_add_right h _) _
 exact le_rfl
theorem occupancy_width{b b':ℕ}(h:b≤b')(a w u r t z N:ℕ):
  occupancy a w b' u r t z N≤occupancy a w b u r t z N:=
 sum_le_sum fun j _=>debit_width (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) h) _) _ _ _
theorem sub_blend{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a:ℕ):
  ((a-c:ℕ):ℚ)≤p*((a-l:ℕ):ℚ)+q*((a-v:ℕ):ℚ):=by
 by_cases h:c≤a
 · rw[Nat.cast_sub h,hb]
   have h₁:(a:ℚ)≤l+((a-l:ℕ):ℚ):=by
    exact_mod_cast (show a≤l+(a-l) by omega)
   have h₂:(a:ℚ)≤v+((a-v:ℕ):ℚ):=by
    exact_mod_cast (show a≤v+(a-v) by omega)
   linarith only[mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
    congrArg (fun y=>y*(a:ℚ)) hs]
 rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
 positivity
theorem debit_blend{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a w d:ℕ):
  (debit a w c d:ℚ)≤p*debit a w l d+q*debit a w v d:=by
 rw[debit_eq,debit_eq,debit_eq]
 split_ifs
 · unfold terms
   simp only[Nat.cast_sum]
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun g _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun k _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun j _=>sub_blend hp hq hs ?_ _
   simp only[Nat.cast_add,hb,Nat.cast_mul,Nat.cast_one,one_mul]
   linarith only[congrArg (fun y=>y*((g:ℚ)+k+j)) hs]
 simp
theorem occupancy_blend{b l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(b:ℚ)=p*l+q*v)(a w u r t z N:ℕ):
  (occupancy a w b u r t z N:ℚ) ≤
   p*occupancy a w l u r t z N+q*occupancy a w v u r t z N:=by
 unfold occupancy roomAt
 simp only[Nat.cast_sum]
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun j _=>debit_blend hp hq hs ?_ _ _ _
 simp only[Nat.cast_add,Nat.cast_mul,hb]
 linarith only[congrArg (fun y=>y*((j+1-z:ℕ):ℚ)*r) hs]
end
section
open Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{v l:ℕ}{p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
theorem blend_pos(hh:0<h₁)(hg:0<h₂)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (eh:h=p₀*h₁+q₀*h₂):0<h:=by
 rw[eh]
 rcases hp.eq_or_lt with h₀|h₀
 · subst p₀
   simp only[zero_add] at hs
   simpa[hs] using hg
 positivity
theorem blend_le(h₀:h₁≤k₁)(h₃:h₂≤k₂)
  (hp:0≤p₀)(hq:0≤q₀)
  (eh:h=p₀*h₁+q₀*h₂)(ek:k=p₀*k₁+q₀*k₂):h≤k:=by
 rw[eh,ek]
 exact add_le_add (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left h₃ hq)
include hs in
theorem blend_const(a:ℚ):a=p₀*a+q₀*a:=by rw[←add_mul,hs,one_mul]
include hs hb he
theorem costH_blend(u:ℕ):
  costH b u s=p₀*costH l u s₁+q₀*costH v u s₂:=by
 unfold costH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(vRate u:ℚ)^3*hs.symm
theorem costM_blend(u a w:ℕ):
  costM b u s a w=p₀*costM l u s₁ a w+q₀*costM v u s₂ a w:=by
 unfold costM
 rw[hb,he]
 linear_combination 20*(vRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem self_blend(u:ℕ):
  costM b u s b u=p₀*costM l u s₁ l u+q₀*costM v u s₂ v u:=by
 unfold costM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(vRate u:ℚ)^2*hs.symm
theorem center_blend(u a w r t z:ℕ)(ε:ℚ):
  costM b u s (a+3) (w+3)+ε+z*costM b u s r t =
   p₀*(costM l u s₁ (a+3) (w+3)+ε+z*costM l u s₁ r t)+
   q₀*(costM v u s₂ (a+3) (w+3)+ε+z*costM v u s₂ r t):=by
 rw[costM_blend hs hb he,costM_blend hs hb he]
 linear_combination ε*hs.symm
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
structure Gate(a w b u r t z n m:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(vRate u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<costH b u s
 cap:costM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*vRate u
 margin:117717*costM b u s (a+3) (w+3)*τ*(density f n+κ/2)≤ε^2*f
 valid:Valid (costH b u s) (costM b u s b u) (costM b u s r t)
  (costM b u s (a+3) (w+3)+ε+z*costM b u s r t) (density f n)
  a m (occupancy a w b u r t z a) κ σ
namespace Gate
theorem blend(h₁:Gate a w l u r t z n m s₁ f κ ε τ σ)
  (h₂:Gate a w v u r t z n m s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  Gate a w b u r t z n m s f κ ε τ σ:=by
 have hh:=costH_blend hs hb he u
 have hk:=self_blend hs hb he u
 have hm:=costM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..)⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring
variable(h:Gate a w b u r t z n m s f κ ε τ σ)
include h
theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤229)
  (hl:1≤l)(hl':l≤229)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 apply gauge hu (by omega) h.first _ hl (by omega) he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:Gauge B b u l s)(ht:0≤τ)(hε:0<ε)(hf:0<f):
  Margin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 have hκ:0≤κ:=le_trans (hg.mixed_eq b u ▸ charge_nonneg hg.toRoom l b u b u) h.cap
 have hd:0≤density f n+κ/2:=add_nonneg (mul_nonneg (div_nonneg (by norm_num) hf.le) (Nat.cast_nonneg n)) (by linarith only[hκ])
 have hc:=charge_nonneg hg.toRoom l b u (a+3) (w+3)
 have hm:117717*charge B l b u (a+3) (w+3)*τ*(density f n+κ/2) ≤
   117717*charge B l b u (a+3) (w+3)*τ*(density f n+κ/2):=by
  have h0:0≤charge B l b u (a+3) (w+3)*τ*(density f n+κ/2):=mul_nonneg (mul_nonneg hc ht) hd
  linarith only[h0]
 have hm':117717*charge B l b u (a+3) (w+3)*τ*(density f n+κ/2)≤ε^2*f:=by
  rw[hg.mixed_eq]
  exact h.margin
 refine le_trans ?_ (hm.trans hm')
 exact mul_le_mul_of_nonneg_left (min_le_left _ _)
  (mul_nonneg (mul_nonneg (by norm_num) hc) ht)
end Gate
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def Licensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<ε∧0≤τ∧Gauge B b u l s∧Gate a w b u r t z n m s f κ ε τ σ
theorem bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤229):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤229∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩
theorem Licensed.between{s₁ s₂:ℕ}
  (h₁:Gate a w l u r t z n v (s₁:ℚ) f κ ε τ σ)
  (h₂:Gate a w v u r t z n v (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤229)(hl:l≤b)(hv:b≤v):
  Licensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=Gate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,hv,hε,hτ,hg,hh⟩
theorem origin_gauge(hu:3≤u)(hb:b≤229):
  ∃B:Box Coord,∃l,Gauge B b u l (originRate b u):=by
 have h₁:33*vRate u≤originRate b u:=le_max_left ..
 have h₂:40*(b-1)≤originRate b u:=le_max_right ..
 exact gauge (l:=1) hu (by omega) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  Dp Dp (j:=originRate b u) (by simp)
end
end
end Scalar7109.Layers
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71
noncomputable section
namespace Aster71.Trace
def scalarPulse(_:ℕ):=79027
def scalarCash(_:ℕ)(_:Bool):=79027*75318+1510*117717
def scalarFresh(v:ℕ)(cut:Bool):=scalarCash v cut+117717
theorem scalarPulse_base(v:ℕ):77250≤ scalarPulse v∧scalarPulse v≤91673:=by
 unfold scalarPulse
 decide
theorem scalarPulse_cover{v s:ℕ}(hb:55≤v∧v<97)(hs:s≤194):
  75318*s≤(scalarPulse v-75318)*bound v ∧
  ∀a b:ℚ,b≤(bound v:ℚ)*a→ SpanFits v (scalarPulse v) a b:=by
 have h:bound v=3940:=by unfold bound;split_ifs<;>omega
 rw[h]
 refine⟨by unfold scalarPulse;omega,?_⟩
 intro a b he
 exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb.1,by unfold scalarPulse;decide,by simpa using he⟩))))
theorem scalarSweep_costs(v:ℕ)(cut:Bool){r:Rate}{l:ℕ}(hc:r.c+1≤117717)(hm:r.surface≤75318)
  (_hprod:(r.c+1)*r.surface+117717≤7724500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤(scalarCash v cut)/(l:ℚ)^2 ∧
  ((scalarPulse v)/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*((Shadow.tariffLimit cut:ℚ)/l) ≤
   (scalarCash v cut)/(l:ℚ)^2 ∧
  (scalarCash v cut)/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤(scalarFresh v cut)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117717:=by exact_mod_cast hc
 have hv:(r.surface:ℚ)≤75318:=by exact_mod_cast hm
 unfold scalarFresh scalarCash Shadow.tariffLimit scalarPulse
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · push_cast;linarith only[hh]
 · split_ifs<;>push_cast<;>linarith only[hh,hv,Nat.cast_nonneg (α:=ℚ) r.c]
 · push_cast;linarith only[hh]
end Aster71.Trace
end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
section
theorem Trace.scalarSweep_closed(h:Trace B₀ D T j₀ l s v₀ (Trace.scalarPulse v₀))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T v₀)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:=(Trace.scalarPulse_base v₀).1
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(Trace.scalarPulse v₀) from
   (Nat.mul_le_mul_right l ht).trans (by clear * - hl h3 hpay hl'; omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by clear * - hl hl' hw; omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by clear * - hl hl' hw; omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<Trace.scalarPulse v₀:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤Trace.scalarPulse v₀ by exact_mod_cast hpay)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]
end
section
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
section
theorem Trace.scalarSweep_cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hwidth:s≤194)(hrange:55≤v₀∧v₀<97)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)
  (ht:Tangent ((scalarMotion d R).differential d) G)
  (h₁:(scalarMotion d R).Small B₀.S s)(h₂:(scalarMotion d R).Small B₀.T v₀)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.Isolated d G R U V L)
  (hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((Trace.scalarPulse v₀)/(l:ℚ)):=by
 have hpos:0<Trace.scalarPulse v₀:=lt_of_lt_of_le Dp (Trace.scalarPulse_base v₀).1
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.scalarPulse v₀):=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hbudget,hspan⟩:=Trace.scalarPulse_cover hrange hwidth
 obtain⟨hc,hc'⟩:=h.long_fit hj rfl hreg' h₁ h₂ hr (by clear * - hn; omega) hmax hs hv
  (Trace.scalarPulse_base v₀) hbudget hspan hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.scalarSweep_closed hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by clear * - hjdim hdim'; omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end
section
variable{b₀ w₀ w₁:ℕ}
section
theorem Trace.scalarSweep_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hwidth:s≤194)(hrange:55≤v₀∧v₀<97)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤229)(hw:w₀≤98)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  {cut:Bool}(hcut:cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧WeightCap Fin.val 110 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.scalarCash v₀ cut)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 have h₁:(scalarMotion d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.ordinary hb
 have h₂:(scalarMotion d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by clear * - hVd; omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.wide_implies_tangent he (p:=2130706433) Dp Dp
  hLaw hb hw' hjet.aligned hreg hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed Dp hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_wide hh.prime hh.dim_eq hR hR' ht he (hv.trans hs) hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hcut hU' hmem
 have hgd:affineDegree G≤1982000:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:229*7652≤1982000)
 have hpd:=active_partial (hdeg.trans_lt (by decide:229<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 have hyc:=Trace.scalarSweep_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hwidth hrange hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (scalarSweep_costs v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hplus:0<Trace.scalarPulse v₀:=lt_of_lt_of_le Dp (Trace.scalarPulse_base v₀).1
 have hheavy:Heavy B₀ G Y₀ j₀ s v₀ l ((Trace.scalarPulse v₀)/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.singular hr (by clear * - hn; omega) hj hreg₁ rfl h₁ h₂)
end
section
theorem JetData.scalarSweep_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hwidth:s≤194)(hrange:55≤v₀∧v₀<97)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤229)(hw':w₀≤98)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  {cut:Bool}(haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   (cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧WeightCap Fin.val 110 V) ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 ((Trace.scalarFresh v₀ cut)/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.scalarSweep_costs v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by clear * - hl h3 hc' hc; omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:(Trace.scalarCash v₀ cut)/(l:ℚ)^2≤(Trace.scalarFresh v₀ cut)/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by clear * - hb'; omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by clear * - hw hf'; omega
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.scalarSweep_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hwidth hrange
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.wide_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.wide_short hu' (hu.ordinary.trans hb')) hVk
end
end
end
end Aster71
end
noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem Gate.deny(h:Gate a w b u r t z n m s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)
  (hg:Gauge B b u l s)
  (ht:Tested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.account ht hp hS hD (h.fit hg hτ he ht.price) h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[sheets,center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁
theorem Licensed.deny(h:Licensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},Band B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117717/(l:ℚ))):False:=by
 obtain⟨B,l,m,s,κ,ε,τ,hm,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:Tested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hg ht hS hn hS' hD
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 {R:MvPolynomial Coord (Polynomial k)}{p:ℕ}
theorem sheet_partial(h:Sheet Fin.val n m R):
  Sheet Fin.val n m (pderiv 3 R):=by
 have hs (x) (hx:x∈(pderiv 3 R).support):
   x+Finsupp.single 3 1∈R.support:=by
  rw[MvPolynomial.mem_support_iff,coeff_pderiv] at hx
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
 constructor
 · intro x hx
   have hd:=h.1 _ (hs _ hx)
   rw[map_add Finsupp.degree,Finsupp.degree_single] at hd
   rw[coeff_pderiv,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add]
   exact Nat.add_le_add_right Polynomial.natDegree_mul_le _ |>.trans (by
    rw[Polynomial.natDegree_natCast];omega)
 intro x hx
 have h₂:=h.2 _ (hs _ hx)
 rw[map_add,map_add,Finsupp.degree_single] at h₂
 omega
theorem short_partial(h:ShortEq k F):ShortEq k (pderiv 3 F):=by
 obtain⟨R,n,m,hs,hn,rfl⟩:=h
 exact⟨_,n,m,sheet_partial hs,hn,pderiv_map⟩
theorem drop_power[CharP E p](h:Prime H)(hd:pderiv 3 H≠0)
  (hj:0<j)(hp:j<p)
  (hF:¬H^(j+1)∣F)(hj':H^j∣F):
  ¬ H^j∣pderiv 3 F:=by
 obtain⟨G,rfl⟩:=hj'
 have hG:¬H∣G:=by
  intro h₀
  exact hF (by rw[pow_succ];exact mul_dvd_mul_left _ h₀)
 have h₀:(j:E)≠0:=
  fun hz=>Nat.not_dvd_of_pos_of_lt hj hp ((CharP.cast_eq_zero_iff E p j).mp hz)
 have h₁:¬ H∣(j:MvPolynomial Coord E):=by
  intro he
  have hu:IsUnit (j:MvPolynomial Coord E):=by
   rw[←map_natCast (MvPolynomial.C (σ:=Coord) (R:=E))]
   exact(isUnit_iff_ne_zero.mpr h₀).map _
  exact h.not_isUnit (isUnit_of_dvd_unit he hu)
 intro hx
 rw[pderiv_mul,pderiv_pow] at hx
 have hy:=(dvd_add_left (dvd_mul_right (H^j) (pderiv 3 G))).mp hx
 have hz:H^(j-1)*H∣H^(j-1)*((j:MvPolynomial Coord E)*pderiv 3 H*G):=by
  rw[←pow_succ,Nat.sub_add_cancel hj]
  convert hy using 1
  ring
 have hw:=(mul_dvd_mul_iff_left (pow_ne_zero (j-1) h.ne_zero)).mp hz
 have hs:=(h.dvd_or_dvd ((h.dvd_or_dvd hw).resolve_right hG)).resolve_left h₁
 exact partial_out hd (Ideal.mem_span_singleton.mpr hs)
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def brief(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧WeightCap Fin.val 3284 F∧ShortEq k F∧ ∀x∈T,F∈thick (y x) j
def aux(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧WeightCap Fin.val 3284 F∧ShortEq k F∧ ∀x∈T,eval (y x) F=0
theorem brief.lower(h:brief k T y a (j+1) F):brief k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem brief.diff(h:brief k T y a (j+1) F):brief k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx=>partial_thick 3 (h.2.2.2 x hx)⟩
 exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))
theorem brief.extract(h:brief k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  aux k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←thick_one]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem Supply.auxiliary(h:Supply T y a w a (brief k T y a) σ)
  (hp:Prior D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(occupancy a w b u r t z a:ℚ)<σ):
  aux k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
theorem aux.subset(h:aux k T y a H)(hS:S⊆T):
  aux k S y a H:=by
 obtain⟨F,hF,h₁,h₂,h₂',h₃⟩:=h
 exact⟨F,hF,h₁,h₂,h₂',fun x hx=>h₃ x (hS hx)⟩
end
end Scalar7109.Layers
end
noncomputable section
namespace Scalar7109
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open Aster71.Census
open Scalar7109.Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def projectedCost(b u:ℚ)(s v:ℕ)(hit:Bool):=
 let w:=if hit then (3:ℕ) else 2
 (stripFee s v:ℚ)*((6*u+6*w*b-11*u*w)*v+12*u*w*s)*v/36
theorem TypeCap.lower_count{hit:Bool}
  (hc:TypeCap R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlist:∀ ⦃z⦄,z∈f.labels→(f.g z).natDegree≤131071)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)(h₀:ShortEq k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)(h2:hit=false→2∉R.vars)
  (hb:b₀≤y)(hdeg:y≤229)(hs:2*(y-1)≤ s)
  (hv:∀i:Coord,i∈R.vars→active R i→0< i.val→2*(u₀-i.val)+1≤v₀)(hw:v₀<s):
  (T.card:ℚ)≤projectedCost y u₀ s v₀ hit:=by
 obtain⟨i,hi,ha⟩:=hc.active_last
 have hi':=hc.variable_pos hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 have hpos:=hv i hi ha hi'
 let B₀:=scalarBox (6*s) v₀ (by omega) (by clear * - hw; omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:Speeds B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 let j:Coord:=if hit then 3 else 2
 have hij:i<j:=by
  unfold j
  split
  · exact h₃
  · rename_i hh
    have hne:i≠2:=by
     rintro rfl
     exact h2 (by cases hit<;>first | rfl | exact False.elim (hh rfl)) hi
    omega
 have hl:=(hc.model hR).narrowIndex hj @hlist hr hd h₀ hi ha h₃ ht he hsp (by clear * - hb hdeg hs hi' hne h₃; omega)
  (hv i hi ha hi') (by omega) hij
 refine hl.trans ?_
 change ((stripFee s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 j.val≤_
 have hjv:j.val=(if hit then (3:ℕ) else 2):=by cases hit<;>rfl
 rw[hjv]
 unfold mixed projectedCost
 dsimp only
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 have hle:=mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ)))
  (Nat.cast_nonneg (stripFee s v₀):(0:ℚ)≤_)
 cases hit<;>norm_num<;>linarith only[hle]
end Census
end Scalar7109
end
noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def longSum:ℚ:=109500834198173372932122724/47215
def shortSum:ℚ:=40148294330581605109/47215
structure Setup(f:Family) (y:K→ Coord→E) where
 basis:f.Basis
 rate:Rate
 rates:rate.Valid basis.d
 ι:K →+* E
 base:E
 d:Derivation ℤ E E
 jets:JetData f ι base d y f.labels 3 2130706433
 supply:Supply f.labels y 148213 63000 148213 (fun _ _=>True) longSum
structure Concrete(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E) extends Setup f y where
 scalar_degree:∀{z},z∈f.labels→(f.g z).natDegree≤131071
 base_eq:base=algebraMap (Polynomial k) E Polynomial.X
 properties:PhysicalBase k d ι 2130706433
 supply':Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) shortSum
structure Incidence(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop extends TypeCap H b u where
 inside:S⊆f.labels
 nonempty:S.Nonempty
 vanishes:∀z∈S,eval (y z) H=0
structure Full(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop
  extends Incidence f y H b u S where
 active:3∈H.vars
 small:b≤229
theorem Concrete.jets_at(g:Concrete k f y)(hS:S⊆f.labels):
  JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433:=by
 rw[←g.base_eq]
 exact g.jets.sub hS le_rfl
theorem Incidence.projected{hit:Bool}(h:Incidence f y H b u T)(g:Concrete k f y)
  (hpoly:PolyBox k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(h2:hit=false→2∉H.vars)(hb:b≤ m)(hm:m≤229)
  (hw:v<2*(m-1))
  (hv:∀i:Coord,i∈H.vars→active H i→0< i.val→2*(u-i.val)+1≤v):
  (T.card:ℚ)≤Scalar7109.Census.projectedCost m u (↑(2*(m-1):ℕ)) v hit:=
 Scalar7109.Census.TypeCap.lower_count h.toTypeCap (g.jets_at h.inside) (fun {_} hz=>g.scalar_degree hz) g.rates g.properties
  (hpoly.short hq (h.degree.le.trans (hb.trans (hm.trans (by decide:229≤251)))))
  h.nonempty h.vanishes hu h₀ h2 hb hm le_rfl hv hw
namespace Full
variable(h:Full f y H b u T)
include h
theorem low:3≤u:=h.mem_index h.active
theorem derivative:pderiv 3 H≠0:=
 active_partial (h.degree.le.trans_lt (h.small.trans_lt (by decide:229<2130706433))) h.active
theorem unit(g:Setup f y)(hg:Gauge B b u l s):
  B.Scene H T y (fun _=>1) (117717^2/(l:ℚ)^2) (117717/(l:ℚ)):=
 let hb:=hg.band h.toTypeCap h.active
 let hj:=g.jets.sub h.inside le_rfl
 hb.scene g.rates Dp hj
  (fun z hz=>by rw[thick_one,aeval_eq_eval];exact h.vanishes z hz)
  (by simpa using card_pos.mpr h.nonempty) (by positivity)
  ((hb.ordinary g.rates Dp hj).mono (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
end Full
end
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def slice(b u a w:ℕ):ℚ:=
 (117717^2/720)*costM b u (originRate b u) a w
def discard(b u:ℕ):ℚ:=slice b u b u
theorem Gauge.convert(h:Gauge B b u l (originRate b u))(a w:ℕ):
  (117717^2/(l:ℚ)^2)*mixed B.a B.b b u a w=slice b u a w:=by
 rw[slice,←h.mixed_eq,←renormalize h.speed.pos]
 ring
namespace Full
variable(h:Full f y H b u T)
include h
theorem singular(g:Setup f y):
  ((T.filter (fun z=>eval (y z) (pderiv 3 H)=0)).card:ℚ)≤discard b u:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 exact((h.model hg.toRoom).derivative_bound (h.unit g hg) h.derivative).trans_eq
  (Gauge.convert hg ..)
theorem intersection(g:Setup f y)(hG:G∈flat.frame E a w)(hn:¬H∣G)
  (hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤ slice b u a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[←cap_eq hg.toStandard] at hG
 have he:=(h.model hg.toRoom).portion_bound (h.unit g hg)
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,Gauge.convert hg] at he
 exact he
theorem prior(g:Setup f y)
  (hh:slice b u a w<((z:ℚ)+1)*((T.card:ℚ)-discard b u)):
  Prior H f.labels y a w b u z:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 apply Prior.of_model (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
 rw[Gauge.convert hg,Gauge.convert hg]
 exact hh
theorem graph_count(g:Concrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→secondCost m v≤A):
  (T.card:ℚ)≤522700000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 let q:Aster71.ListFamily:=
  ⟨f.r,f.g,f.labels,f.many,f.mass,fun hz=>(g.scalar_degree hz).trans Dp,f.inj⟩
 obtain⟨L⟩:=q.basis
 obtain⟨r,hr⟩:=Aster71.ListRate.valid L.range
 have hp:Aster71.PhysicalBase k g.d g.ι 2130706433:=
  ⟨g.properties.inclusion,g.properties.deriv,g.properties.char,by decide,le_rfl⟩
 have hj:Aster71.ListJetData q g.ι (ν Polynomial.X) g.d y T 3 2130706433:=by
  have j:=g.jets_at h.inside
  exact⟨j.constant,j.unit,j.char,j.fresh,j.inside,j.values,j.init,j.aligned⟩
 have law:=(h.model hg.toRoom).law
 have hq:Aster71.Law H 3 b (v+2):=⟨law.ordinary,law.index,law.upper⟩
 have small:Aster71.ListShortEq k H:=by
  obtain⟨P,N,c,⟨hh,hm⟩,hl,he⟩:=hF
  refine⟨P,N,c,⟨?_,hm⟩,hl,he⟩
  intro u hu
  exact(Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide:131076≤132080)) _).trans (hh u hu)
 obtain⟨G,heq,hb⟩:=Aster71.graph_decomp hq hv hv' hw hy
 let p:=fun z=>eval (y z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (y z) G.law=0:=
  fun z hz=>heq.symm ▸ h.vanishes z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (y z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 rw[←heq] at h₂ small
 have hh':G.a≠0→3≤v→ Aster71.Census.secondCost m v≤A:=by
  rw[G.pd_law] at h₂
  exact h₂
 have bound:=Aster71.Graph.regular_count_list hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans Dp) (by omega) hh ha small h₁ hh'
 have hd:=h.singular g.toSetup
 rw[←heq] at hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add bound hd
end Full
end
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def Plain(b u r t z n:ℕ):=
 Licensed 148213 63000 b u r t z n (117717^2) longSum
def shortPrice(u:ℕ):ℕ:=
 if 30≤u∧u≤40 then 6130025973 else 7724500000
theorem shortPrice_pos(u:ℕ):0<(shortPrice u:ℚ):=by
 unfold shortPrice
 split<;>norm_num
theorem shortPrice_bound(v:ℕ):
  Trace.scalarFresh v false≤6130025973:=by
 unfold Trace.scalarFresh Trace.scalarCash
 decide
def Afford(b u r t z n:ℕ):=
 Plain b u r t z n ∨
  ((occupancy 7619 3284 b u r t z 7619:ℚ)<shortSum ∧
   Licensed 148213 63000 b u r t z n (shortPrice u) longSum)
theorem Incidence.coprime(h:Incidence f y H b u T)
  (hd:∀z∈T,eval (y z) D≠0):IsRelPrime D H:=by
 apply IsRelPrime.symm
 apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
 rintro ⟨G,rfl⟩
 obtain⟨z,hz⟩:=h.nonempty
 exact hd z hz (by rw[map_mul,h.vanishes z hz,zero_mul])
namespace Full
variable(h:Full f y H b u T)
include h
theorem plain(g:Setup f y)(hp:Prior D f.labels y 148213 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:Plain b u r t z n):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.scene g.rates Dp hj ho hw (by positivity)
  ((hb.ordinary g.rates Dp hj).mono (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
theorem afford(g:Concrete k f y)(hp:Prior D f.labels y 148213 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(hsmall:b≤97)(h₀:0<n)(he:Afford b u r t z n):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.plain g.toSetup hp hd ha h₀ he
 have hx:=Supply.auxiliary g.supply' (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  (shortPrice_pos u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.scene g.rates Dp hj ho hw (shortPrice_pos u).le ?_
 unfold shortPrice
 split
 · rename_i hu
   obtain⟨κ₀,hι⟩:=g.properties.inclusion
   have hn':=g.properties.length
   have hx':=g.rates.bounds.2.2.1
   have hcap:=h.small
   refine(hj.scalarSweep_reduced (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.rates
    (by clear * - hx'; omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
    (hb.speed.vertical.trans hb.room.flat.le)
    (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;clear * - hsmall hu; omega)
    (by unfold sRate vRate;omega) (by unfold vRate;clear * - hu; omega)
    hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;clear * -; omega) hb.active hcap (by omega) hb.prime hR hm
    ⟨F,hF,hdeg.trans Dp,hfw,(by simp),hsf,hv⟩).mono ?_
   exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (shortPrice_bound (vRate u))) (by positivity)
 exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
end Full
end
end Scalar7109.Layers
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71
noncomputable section
namespace Scalar7109.Factors
open Aster71.Factors
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
section
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
theorem mapped_degree(ι:E →+* L)(H:MvPolynomial Coord E):
  (MvPolynomial.map ι H).totalDegree=H.totalDegree:=by
 rw[totalDegree,totalDegree,support_map_of_injective _ ι.injective]
theorem mapped_index(ι:E →+* L)(H:MvPolynomial Coord E):
  idx (MvPolynomial.map ι H)=idx H:=by
 unfold idx weightedTotalDegree
 rw[support_map_of_injective _ ι.injective]
theorem paired(h:TypeCap H b u)(hp:TypeCap P n m)
  (hd:P∣ρ H)(hn:¬Prime (ρ H)):
  2*n≤b∧2*m≤u ∧
   ∃Q:MvPolynomial Coord L,TypeCap Q n m∧Q∣ρ H∧ ¬P∣Q:=by
 obtain⟨g,hg⟩:=moved h.prime hp.prime hd hn
 have hq:Prime (twist g P):=(MulEquiv.prime_iff _).mpr hp.prime
 have ht:TypeCap (twist g P) n m:=⟨hq,
  (mapped_degree g.toRingEquiv.toRingHom P).trans hp.degree,
  (mapped_index g.toRingEquiv.toRingHom P).trans hp.index⟩
 have h₀:=Covers.base hd g
 have hc:=hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
 have hr:=hc.mul_dvd hd h₀
 obtain⟨W,hw⟩:=hr
 have hl:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hw':W≠0:=right_ne_zero_of_mul (hw ▸ hl)
 have hp':=mul_ne_zero hp.prime.ne_zero hq.ne_zero
 have h₁:=(mapped_degree (algebraMap E L) H).trans h.degree
 have h₂:=(mapped_index (algebraMap E L) H).trans h.index
 rw[hw,totalDegree_mul_of_isDomain hp' hw',
  totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
 rw[hw,idx,weight_mul _ hp' hw',weight_mul _ hp.prime.ne_zero hq.ne_zero,
  ←idx,←idx,hp.index,ht.index] at h₂
 exact⟨by omega,by omega,_,ht,h₀,hg⟩
theorem first_factor(h:TypeCap H b u):
  ∃P:MvPolynomial Coord L,Prime P∧P∣ρ H:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hu:¬IsUnit (ρ H):=by
  intro hu
  exact h.degree_pos.ne' <| ((mapped_degree (algebraMap E L) H).trans h.degree).symm.trans
   (isUnit_iff_totalDegree_of_isReduced.mp hu).2
 obtain⟨Q,hQ,hd⟩:=WfDvdMonoid.exists_irreducible_factor hu hn
 exact⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩
end
section
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Aster71.Layers
open Koala73.Protocol Layers
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {ι:K →+* E}{w:E}{d:Derivation ℤ E E}
def extended(L:Type)[Field L][Algebra E L](y:K→ Coord→E):=
 fun z=>extPoint L (y z)
variable(L) in
theorem extend_jets(h:JetData f ι w d y T 3 n):
  ∃D:Derivation ℤ L L,JetData f ((algebraMap E L).comp ι)
   (algebraMap E L w) D (extended L y) T 3 n:=by
 have:=Algebra.FormallyEtale.of_isSeparable E L
 obtain⟨D,hD⟩:=Koala73.Polar.prolong L d
 let j:=algebraMap E L
 refine⟨D,fun c=> ?_,?_,fun i hi=> ?_,fun a=> ?_,h.inside,?_,fun z hz=> ?_,
  fun z hz i hi=> ?_⟩
 · rw[RingHom.comp_apply,hD,h.constant,map_zero]
 · rw[hD,h.unit,map_one]
 · simpa only[map_add,map_natCast,map_one] using
    ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
 · simpa only[nodeAt,RingHom.comp_apply,map_sub] using
    ((map_ne_zero_iff j j.injective).mpr (h.fresh a))
 · intro x hx z hz he
   exact h.values hx hz (j.injective he)
 · change algebraMap E L (y z 0)=_
   rw[h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
    Polynomial.map_map]
 change D (algebraMap E L (y z i))=algebraMap E L (y z _)
 rw[hD,h.aligned z hz i hi]
end
section
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Aster71.Layers hiding Supply
open Koala73.Protocol Layers Module
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {V:Submodule E (MvPolynomial Coord E)}{j w:ℕ}
theorem map_around(x:Coord→E)(H:MvPolynomial Coord E):
  around (extPoint L x) (ρ H)=ρ (around x H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add H F ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X H i ih=>rw[map_mul,map_mul,ih,map_mul,map_mul];simp[around,extPoint]
theorem map_contact(h:H∈thick x j):ρ H∈thick (extPoint L x) j:=by
 refine in_thick.mpr fun i hi=> ?_
 rw[map_around,coeff_map,in_thick.mp h i hi,map_zero]
def liftSpace(L:Type)[Field L][Algebra E L](V:Submodule E (MvPolynomial Coord E)):=
 Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V:Set (MvPolynomial Coord E)))
theorem lift_stage(h:Stage T y b w j V):
  Stage T (extended L y) b w j (liftSpace L V):=by
 refine⟨Submodule.span_le.mpr ?_,fun F hF z hz=> ?_⟩
 · rintro _ ⟨G,hG,rfl⟩
   exact Extension.frame _ (h.cap hG)
 have he:liftSpace L V≤(thick (extended L y z) j).restrictScalars L:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨G,hG,rfl⟩
  exact map_contact (h.contact _ hG z hz)
 exact he hF
theorem full_rank(V:Submodule E (MvPolynomial Coord E)):
  Box.imageDim ⊥ V=finrank E V:=by
 apply(Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
 intro x y h
 exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
  ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
   (sub_eq_zero.mpr h))))
theorem lift_rank(L:Type)[Field L][Algebra E L](h:Stage T y b w j V):
  finrank E V≤finrank L (liftSpace L V):=by
 let _:=Submodule.finiteDimensional_of_le h.cap
 let _:=Submodule.finiteDimensional_of_le (lift_stage (L:=L) h).cap
 rw[←full_rank,←full_rank]
 exact Extension.rank bot_le (fun F hF=>Submodule.subset_span ⟨_,hF,rfl⟩)
def long_lift(L:Type)[Field L][Algebra E L]{σ:ℚ}(h:Scalar7109.Layers.Supply T y b w n (fun _ _=>True) σ):
  Scalar7109.Layers.Supply T (extended L y) b w n (fun _ _=>True) σ where
 spaces j:=liftSpace L (h.spaces j)
 proper j hj:=lift_stage (h.proper j hj)
 rows _ _:=fun F _=>Submodule.subset_span (show True from trivial)
 lower:=h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=>
  lift_rank L (h.proper j (mem_range.mp hj))))
theorem setup_lift(L:Type)[Field L][Algebra E L][IsGalois E L](g:Scalar7109.Layers.Setup f y):
  Nonempty (Scalar7109.Layers.Setup f (extended L y)):=by
 obtain⟨D,hD⟩:=extend_jets L g.jets
 exact⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
end
section
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Aster71.Layers hiding Supply
open Extension Layers Koala73.Protocol
variable{c:L}{ℓ:L →ₗ[E] E}
 {I:Ideal (MvPolynomial Coord E)}{r t z w j:ℕ}
 {y:K→ Coord→E}{T:Finset K}
theorem project_C(ℓ:L →ₗ[E] E)(c:L):
  project ℓ (MvPolynomial.C c)=MvPolynomial.C (ℓ c):=by
 ext a
 rw[project_coeff,coeff_C,coeff_C]
 split_ifs<;>simp
theorem project_shift(ℓ:L →ₗ[E] E)(x:Coord→E)(F:MvPolynomial Coord L):
  project ℓ (around (extPoint L x) F)=around x (project ℓ F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[around,project_C]
 | add F G ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X F i ih=>
  have he:MvPolynomial.X i=ρ (MvPolynomial.X i):=(map_X ..).symm
  rw[map_mul,he,project_mul,map_mul (around x),map_around,project_mul,ih]
theorem project_contact(h:F∈thick (extPoint L x) j):
  project ℓ F∈thick x j:=by
 refine in_thick.mpr fun i hi=> ?_
 rw[←project_shift,project_coeff,in_thick.mp h i hi,map_zero]
theorem support_project(ℓ:L →ₗ[E] E)(F:MvPolynomial Coord L):
  (project ℓ F).support⊆F.support:=by
 intro i hi
 rw[mem_support_iff,project_coeff] at hi
 exact mem_support_iff.mpr (fun h=>hi (by rw[h,map_zero]))
theorem projected(h:∀ℓ:L →ₗ[E] E,project ℓ F∈I):F∈I.map ρ:=by
 induction F using WellFounded.induction (measure (fun g:MvPolynomial Coord L=>
  g.support.card)).wf with
 | h F ih=>
  by_cases hF:F=0
  · rw[hF];exact Ideal.zero_mem _
  obtain⟨a,ha⟩:=support_nonempty.mpr hF
  obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
  let U:=F.coeff a•ρ (project ℓ F)
  have hu:U∈I.map ρ:=
   ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
  have hs:(F-U).support⊂F.support:=by
   constructor
   · intro i hi
     by_contra hn
     apply mem_support_iff.mp hi
     unfold U
     rw[coeff_sub,coeff_smul,coeff_map,project_coeff,
      notMem_support_iff.mp hn]
     simp
   intro he
   apply mem_support_iff.mp (he ha)
   unfold U
   rw[coeff_sub,coeff_smul,coeff_map,project_coeff,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
  have hh:F-U∈I.map ρ:=by
   refine ih _ (Finset.card_lt_card hs) ?_
   intro d
   unfold U
   rw[map_sub,project_smul]
   exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
  exact(sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu
theorem lift_prior[IsGalois E L](h:Prior D T y b w r t z):
  Prior (ρ D) T (extended L y) b w r t z:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
 refine⟨hn,h.degree.trans_eq (mapped_degree _ _).symm,h.index.trans_eq
  (mapped_index _ _).symm,fun {j F} hF hc=> ?_⟩
 rw[←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
 apply projected
 intro ℓ
 apply Ideal.mem_span_singleton.mpr
 obtain⟨h₁,h₂⟩:=flat.mem_frame.mp hF
 exact h.divides (flat.mem_frame.mpr
  ⟨h₁.via (support_project ℓ F),h₂.via (support_project ℓ F)⟩)
  (fun x hx=>project_contact (hc x hx))
end
section
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Aster71.Layers hiding Supply
open Layers Koala73.Protocol
variable[Infinite E][Infinite L][IsSepClosed L][CharP L 2130706433][CharP E 2130706433]
 {f:Family}{y:K→ Coord→E}{T:Finset K}
theorem active(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hx:pderiv 3 H≠0):3∈P.vars:=by
 have hm:pderiv 3 (ρ H)≠0:=by
  rw[pderiv_map]
  exact(map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
 by_contra hn
 have hv:=pderiv_eq_zero_of_notMem_vars hn
 apply partial_out hm
 apply Ideal.mem_span_singleton.mpr
 apply all_conjugates hH hp hd
 intro g
 obtain⟨R,hr⟩:=Covers.base hd g
 have he:pderiv 3 (twist g P)=0:=by
  rw[twist,mapEquiv_apply,pderiv_map,hv,map_zero]
 rw[hr,pderiv_mul,he,zero_mul,zero_add]
 exact dvd_mul_right ..
theorem accessible(hp:Prime P)(hd:pderiv 3 P≠0):
  Accessible (Ideal.span {P}):=by
 obtain⟨x,hx⟩:=Projection.simple_point hp hd
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
  inferInstance,inferInstance,x,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 have he:MvPolynomial.map (algebraMap L L) P=P:=by
  ext a
  rw[coeff_map]
  rfl
 rw[he]
 exact hx
theorem full(h:Scalar7109.Layers.Full f y H b u T)(hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b):
  Scalar7109.Layers.Full f (extended L y) P n m T:=by
 have h₀:=h.small
 exact⟨⟨hp,h.inside,h.nonempty,fun x hx=>through h.prime hp.prime hd (h.vanishes x hx)⟩,
  active h.prime hp.prime hd h.derivative,by omega⟩
theorem two_cost(h:Scalar7109.Layers.Full f y H b u T)(g:Scalar7109.Layers.Setup f y)
  (hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b)(hq:TypeCap Q n m)(hq':Q∣ρ H)(he:¬P∣Q):
  (T.card:ℚ)≤Scalar7109.Layers.discard n m:=by
 obtain⟨g'⟩:=setup_lift L g
 exact(full h hp hd hl).intersection g' (flat_mem.mpr ⟨hq.degree.le,hq.index.le⟩) he
  (fun z hz=>through h.prime hq.prime hq' (h.vanishes z hz))
end
end Scalar7109.Factors
namespace Scalar7109.Layers
open Aster71.Layers hiding Supply
open Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Aster71.Factors
open Factors
structure Trial where
 c:ℕ
 r:ℕ
 t:ℕ
 z:ℕ
 limits:List ℕ
deriving DecidableEq
namespace Trial
variable{W:Trial}
def price(W:Trial)(u:ℕ):=W.c*u*100000000000
def limit(W:Trial)(u:ℕ):=W.limits[u-3]?.getD 0
def width(W:Trial)(_u:ℕ)(_hit:Bool):=97-W.r
def spanV(_W:Trial)(u:ℕ)(hit:Bool):=
 if hit then 2*(u-2)+1 else 2*u-1
def Conditions(W:Trial)(b u:ℕ):=
 3≤u∧u≤3*b∧b+W.r≤97∧u+W.t≤40
structure Checked(W:Trial):Prop where
 rate:0<W.c
 project:∀u:ℕ,0<u→u+W.t≤40 →
  ∀hit:Bool,W.spanV u hit<2*(W.width u hit-1) ∧
  Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit<W.price u
 localPrice:∀b u,W.Conditions b u→ W.limit u<b →
  Afford b u W.r W.t W.z (W.price u)
 foreign:∀b u,3≤u→u≤3*b→2*b+W.r≤97→2*u+W.t≤40 →
  discard b u<W.price (2*u)∨Plain b u W.r W.t W.z (W.price (2*u))
theorem price_mono(W:Trial)(hu:u≤v):W.price u≤W.price v:=
 Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
theorem price_add(W:Trial)(u v:ℕ):W.price (u+v)=W.price u+W.price v:=by
 unfold price
 ring
theorem Checked.positive(h:Checked W)(hu:0<u):0<W.price u:=by
 have:=h.rate
 unfold price
 positivity
theorem Checked.full(h:Checked W)(g:Concrete k f y)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hh:Incidence f y H b u T)(hu:0<u)
  (hb:b+W.r≤97)(hw:u+W.t≤40)(hx:W.price u≤T.card)
  :
  Full f y H b u T:=by
 refine⟨hh,?_,by omega⟩
 by_contra hn
 let hit:=decide ((2:Coord)∈H.vars)
 have hb':b≤W.width u hit:=by unfold width;omega
 have hmiss:hit=false→2∉H.vars:=fun e=>of_decide_eq_false e
 obtain⟨h₁,h₂⟩:=h.project u hu hw hit
 refine h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected (hit:=hit) g hF hm hu hn hmiss
  hb' (by unfold width;omega) h₁ ?_))
 intro i _ ha hi
 unfold spanV
 split
 · rename_i e
   have hl:=ha 2 (of_decide_eq_true e)
   have h2:2≤ i.val:=hl
   clear * - hu hi hl; omega
 clear * - hu hi; omega
end Trial
end
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Aster71.Factors
open Factors
namespace Trial.Checked
variable{W:Trial}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
theorem descent(h:W.Checked)(g:Setup f y)(hh:Full f y H b u T)
  (hp:Prior D f.labels y 148213 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤97)(hw:u+W.t≤40)(hx:W.price u≤T.card):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=Scalar7109.Factors.first_factor (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=Scalar7109.Factors.paired hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.price_mono hu').trans hx
 rcases h.foreign _ _ hg.low ht.index_le (by omega) (by clear * - hw hu'; omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (Scalar7109.Factors.two_cost hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=Scalar7109.Factors.setup_lift L g
 have hd' (x) (h₀:x∈T):eval (Scalar7109.Factors.extended L y x) (ρ D)≠0:=by
  rw[Scalar7109.Factors.extended,eval_base]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (Scalar7109.Factors.lift_prior hp) hd'
  (Scalar7109.Factors.accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:W.Checked)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:Prior D f.labels y 148213 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤97)(hw:u+W.t≤40)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hx:W.price u≤T.card)
  :
  Full f y H b u T∧Accessible (Ideal.span {H})∧b≤W.limit u:=by
 have hf:=h.full g hF hm hh hu hb hw hx
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.descent (L:=L) g.toSetup hf hp hd hb hw hx
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 refine⟨hf,ha,le_of_not_gt fun hn=> ?_⟩
 exact hx.not_gt (hf.afford g hp hd ha hF hm (by omega) (h.positive hu)
  (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))
end Trial.Checked
end
end Scalar7109.Layers
section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den(k:Type) [Field k]:=
 (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem base_inj:Function.Injective toE:=
 MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem base_ne(h:H≠0):toE H≠0:=(map_ne_zero_iff _ base_inj).mpr h
theorem base_support(H:MvPolynomial Coord (Polynomial k)):
  (toE H).support=H.support:=support_map_of_injective _ (IsFractionRing.injective ..)
theorem base_degree(H:MvPolynomial Coord (Polynomial k)):
  (toE H).totalDegree=H.totalDegree:=by rw[totalDegree,totalDegree,base_support]
def index(H:MvPolynomial Coord (Polynomial k)):=weightedTotalDegree Fin.val H
theorem base_index(H:MvPolynomial Coord (Polynomial k)):
  idx (toE H)=index H:=by
 unfold idx index weightedTotalDegree
 rw[base_support]
theorem disjoint(h:0<H.totalDegree):
  Disjoint (den k:Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨p,hp,rfl⟩ hh
 have hn:MvPolynomial.C p≠(0:MvPolynomial Coord (Polynomial k)):=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
 obtain⟨F,hF⟩:=Ideal.mem_span_singleton.mp hh
 have h':H*F≠0:=hF ▸ hn
 have he:=congrArg MvPolynomial.totalDegree hF
 rw[totalDegree_C,totalDegree_mul_of_isDomain
  (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
 omega
theorem local_prime(h:Prime H)(hd:0<H.totalDegree):Prime (toE H):=by
 have hp:=IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
 exact(Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp
theorem local_dvd(h:Prime H)(hd:0<H.totalDegree):
  toE H∣toE F↔H∣F:=by
 have hc:=IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton] at hc
 rw[←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
 rfl
end Scalar7109.Raw
end
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71
noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
section
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def flip:MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k):=
 eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i=>Polynomial.C (MvPolynomial.X i))
theorem flip_C (p:Polynomial k):
  flip (MvPolynomial.C p)=Polynomial.map MvPolynomial.C p:=
 eval₂Hom_C ..
theorem flip_X (i:Coord):
  flip (MvPolynomial.X i:MvPolynomial Coord (Polynomial k)) =
   Polynomial.C (MvPolynomial.X i):=
 by rw[flip,MvPolynomial.eval₂Hom_X']
theorem flip_coeff (F:MvPolynomial Coord (Polynomial k)) (n:ℕ) (a:Coord →₀ ℕ):
  ((flip F).coeff n).coeff a=(F.coeff a).coeff n:=by
 induction F using MvPolynomial.induction_on generalizing a with
 | C p=>
  rw[flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
  split<;>simp
 | add F G ih ih'=>
  rw[map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
 | mul_X F i ih=>
  rw[map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
  split<;>simp[ih]
def wide:MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k:=
 (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip
theorem wide_coeff (F:MvPolynomial Coord (Polynomial k)) (n:ℕ) (a:Coord →₀ ℕ):
  (wide F).coeff (a.optionElim n)=(F.coeff a).coeff n:=by
 rw[←optionEquivLeft_coeff_coeff,←flip_coeff]
 change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a=_
 rw[AlgEquiv.apply_symm_apply]
theorem wide_ne (h:F≠0):wide F≠0:=by
 intro he
 apply h
 ext a n
 rw[←wide_coeff,he]
 simp
def weight (d:ℕ) (i:Option Coord):=i.elim 1 (fun _=>d)
theorem weight_eq (d n:ℕ) (a:Coord →₀ ℕ):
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
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def altitude (d:ℕ) (F:MvPolynomial Coord (Polynomial k)):=
 weightedTotalDegree (weight d) (wide F)
theorem altitude_iff:
  altitude d F≤ m↔Height d m F:=by
 rw[altitude,cap_equiv]
 constructor
 · intro h a ha
   have hp:F.coeff a≠0:=mem_support_iff.mp ha
   have hi:a.optionElim (F.coeff a).natDegree∈(wide F).support:=by
    rw[mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
   simpa only[weight_eq] using h _ hi
 intro h a ha
 have hx:=mem_support_iff.mp ha
 conv at hx=>lhs;rw[←Finsupp.optionElim_some a,wide_coeff]
 have hn:F.coeff a.some≠0:=by
  intro hz
  exact hx (by rw[hz,Polynomial.coeff_zero])
 have hn':=h _ (mem_support_iff.mpr hn)
 rw[←Finsupp.optionElim_some a,weight_eq]
 exact(Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'
theorem ceiling (d:ℕ) (F:MvPolynomial Coord (Polynomial k)):
  Height d (altitude d F) F:=
 altitude_iff.mp le_rfl
theorem altitude_mul (hF:F≠0) (hG:G≠0) (d:ℕ):
  altitude d (F*G)=altitude d F+altitude d G:=by
 unfold altitude
 rw[map_mul,weight_mul _ (wide_ne hF) (wide_ne hG)]
theorem altitude_mono (hd:d≤n) (F:MvPolynomial Coord (Polynomial k)):
  altitude d F≤altitude n F:=by
 apply altitude_iff.mpr
 intro i hi
 exact(Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _).trans (ceiling n F i hi)
theorem altitude_degree (d:ℕ) (hF:F≠0):
  d*F.totalDegree≤altitude d F:=by
 obtain⟨i,hi,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
  (fun x=>x.sum fun _ a=>a)
 rw[totalDegree,he]
 have h₀:=ceiling d F i hi
 exact(Nat.le_add_left _ _).trans h₀
theorem altitude_factors (d:ℕ) (hF:F≠0) (hH:H∣F):
  altitude d H≤altitude d F:=by
 obtain⟨G,rfl⟩:=hH
 rw[altitude_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)]
 exact Nat.le_add_right ..
end
section
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f:Family} {y:K→ Coord→E} {T S₀:Finset K}
 {W:Trial} {D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433] [Infinite E]
theorem index_mul (hf:F≠0) (hg:G≠0):index (F*G)=index F+index G:=by
 let L:=FractionRing (Polynomial k)
 rw[←base_index (E:=L),map_mul,idx,weight_mul _ (base_ne hf) (base_ne hg)]
 exact congrArg₂ Nat.add (base_index F) (base_index G)
theorem index_le_degree (F:MvPolynomial Coord (Polynomial k)):
  index F≤3*F.totalDegree:=by
 let L:=FractionRing (Polynomial k)
 rw[←base_index (E:=L),←base_degree (E:=L) F]
 exact idx_le _
theorem degree_factor (hr:R≠0) (h:H∣R):H.totalDegree≤R.totalDegree:=by
 obtain⟨G,rfl⟩:=h
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
 exact Nat.le_add_right ..
theorem index_factor (hr:R≠0) (h:H∣R):index H≤ index R:=by
 obtain⟨G,rfl⟩:=h
 rw[index_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
 exact Nat.le_add_right ..
structure Seed (f:Family) (y:K→ Coord→E)
  (R:MvPolynomial Coord (Polynomial k)):Prop where
 ne:R≠0
 degree:R.totalDegree≤97
 order:index R≤40
 height:altitude 131071 R<72*178286
 vanishes:∀z∈f.labels,eval (y z) (toE R)=0
 count:10000000000000000=f.labels.card
structure Atom (R H:MvPolynomial Coord (Polynomial k)):Prop where
 prime:Prime H
 divides:H∣R
 positive:0< index H
namespace Atom
variable (h:Atom R H)
include h
theorem degree_pos:0<H.totalDegree:=by
 have:=index_le_degree H
 have:=h.positive
 omega
theorem typeCap:TypeCap (toE H) H.totalDegree (index H):=
 ⟨local_prime h.prime h.degree_pos,base_degree _,base_index _⟩
theorem short_height (hr:Seed f y R):altitude 131071 H<72*178286:=
 (altitude_factors _ hr.ne h.divides).trans_lt hr.height
theorem box (hr:Seed f y R):PolyBox k (72*178286) (toE H):=
 polyBox_map (altitude_iff.mp (h.short_height hr).le)
theorem degree (hr:Seed f y R):H.totalDegree≤97:=
 (degree_factor hr.ne h.divides).trans hr.degree
theorem bound (hr:Seed f y R):index H≤40:=
 (index_factor hr.ne h.divides).trans hr.order
theorem short (hr:Seed f y R):ShortEq k (toE H):=
 (h.box hr).short (by decide) (((base_degree H).le.trans (h.degree hr)).trans (by decide))
theorem native:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
end Atom
end
end
end Scalar7109.Raw
end
namespace Scalar7109.Contact
export Aster71.Contact (
 Shape Form ord ord_eq deg_eq entries entry box
 mem_box box_mono full_box localX lineX lineX_ne lead unitJet
 contact tube tube_C tube_X transfer transfer_eq closed channel
 channel_ker loss shifted cost card_shifted Image project project_zero
 col selected selected_bound col_mem line_hom lead_hom raw_hom raw_mem
 inner_smul raw_succ raw_multiple shifted_multiple mono_eq mono_mem rangeAt upper
 upper_dim Tape pack pack_coeff pack_out pack_inj seriesSpace tape_dim
 series_dim series_mem physical columns physical_dim phys_mem phys_le physical_iff
 cut_dim pi_dim simultaneous accepts vault mem_vault vault_zero vault_bound
 pick loop loop_eq rows rows_eq Stable box_caps var_box
 const_box mul_box coeff_box dilation dilated dilation_stable ord_sum dilation_mono
 dilation_coeff delta recover var_down delta_stable recover_stable defect moves
 tick state state_add state_mul state_moves six_unit Scales scales_exist
 delta_recover recover_delta shear carries shear_dilation scaled_dvd line_coeff scaled_coeff
 clear_index drop_scaled cancel_line line_prime misses_line contact_clear contact_bound rest
 series_box series_zero normalized normal_box normal_dvd pair_unique Paired register
 register_apply paired_dim high_lower Balanced columnList project_smaller loss_inc liftColumn
 column_inj colForm colForm_add project_rows carry_eq lift_relation Precision precision_exists
 same_rank cut_by cut_domain shadow modTest shadow_le channel_zero modTest_zero
 shadow_dim modTest_bound partial_tube_var partial_tube partial_local partial_drop arc arc_eq
 perturb perturb_moves perturb_pass solve_step undo_arc point arc_map arrange
 inverse TiltBound state_deg perturb_height perturb_total packet_dvd packet_zero perturb_zero
 order_of_perturb order_at read_degree partial_height read_field read_zero read_order roots_bound
 sum_shortfall sum_adjust regular_sum multiple multiple_dim factor_physical quotient_pick congruent
 limitAt read_congruent regular_vanish Meter Gain)
end Scalar7109.Contact
namespace Scalar7109.Biv
section
export Aster71.Biv (
 stack rows_eq_stack to_sheet cost_series asNat asNat_eq costFast cost_fast
 prefix_le sheet_transfer sizeBox degBox derBox poleBox size_sheet deg_sheet
 der_sheet deg_tally choose_tally pole_tally massFast degFast derFast poleFast
 mass_fast deg_fast der_fast pole_fast linear_lower linear_exact linear_fast)
end
section
theorem primary_cost:Contact.cost 7619 3284 3284 5645=9319634408498572:=by
 rewrite [cost_fast (by decide)]
 decide+kernel
theorem reserve_cost:Contact.cost 148213 63000 63000 110383=25301482121723087055195:=by
 rewrite [cost_fast (by decide)]
 decide+kernel
end
end Scalar7109.Biv
noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
section
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f:Family} {y:K→ Coord→E} {T S₀:Finset K}
 {W:Trial} {D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433] [Infinite E]
def locus (y:K→ Coord→E) (T:Finset K) (F:MvPolynomial Coord (Polynomial k)):=
 T.filter fun z=>eval (y z) (toE F)=0
theorem locus_mul (y:K→ Coord→E) (T:Finset K)
  (F G:MvPolynomial Coord (Polynomial k)):
  locus y T (F*G)=locus y T F ∪ locus y T G:=by
 ext z
 simp only[locus,mem_filter,mem_union,map_mul,mul_eq_zero,and_or_left]
theorem locus_unit (hu:IsUnit F) (y:K→ Coord→E) (T:Finset K):
  locus y T F= ∅ := by
 apply eq_empty_of_forall_notMem
 intro z hz
 exact((hu.map toE).map (eval (y z))).ne_zero (mem_filter.mp hz).2
theorem locus_zero (h:Prime H) (hu:index H=0)
  (hj:Set.InjOn (fun z=>y z 0) (T:Set K)):
  (locus y T H).card≤H.totalDegree:=by
 rcases Nat.eq_zero_or_pos H.totalDegree with hz|hb
 · have he:=totalDegree_eq_zero_iff_eq_C.mp hz
   have hx:H.coeff 0≠0:=by
    intro hn
    exact h.ne_zero (by rw[he,hn,map_zero])
   have hq:(ν (H.coeff 0))≠0:=(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hx
   have hm:locus y T H= ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have ht:=(mem_filter.mp hz).2
    rw[he,map_C,eval_C] at ht
    exact hq ht
   simp[hm]
 have ht:TypeCap (toE H) H.totalDegree (index H):=
  ⟨local_prime h hb,base_degree _,base_index _⟩
 exact ht.single hu (hj.mono (show locus y T H⊆T from filter_subset _ _))
  (fun z hz=>(mem_filter.mp hz).2)
theorem spread (W:Trial) (hr:R≠0)
  (hj:Set.InjOn (fun z=>y z 0) (T:Set K))
  (h:∀H,Atom R H→(locus y T H).card≤W.price (index H)):
  (locus y T R).card≤R.totalDegree+W.price (index R):=by
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hr rfl)
 | h₂ F hF=>simp[locus_unit hF]
 | h₃ F H hF hp ih=>
  have h₀:(locus y T H).card≤H.totalDegree+W.price (index H):=by
   rcases Nat.eq_zero_or_pos (index H) with he|he
   · exact(locus_zero hp he hj).trans (Nat.le_add_right ..)
   exact(h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
  have h₁:=ih hF (fun G hG=>
   h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
  rw[locus_mul,totalDegree_mul_of_isDomain hp.ne_zero hF,
   index_mul hp.ne_zero hF,W.price_add]
  exact(card_union_le ..).trans (by omega)
end
section
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f:Family} {y:K→ Coord→E} {T S₀:Finset K}
 {W:Trial} {D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433] [Infinite E]
def rest (f:Family) (y:K→ Coord→E) (D:MvPolynomial Coord (Polynomial k)):=
 f.labels.filter fun x=>eval (y x) (toE D)≠0
def sites (f:Family) (y:K→ Coord→E) (D H:MvPolynomial Coord (Polynomial k)):=
 locus y (rest f y D) H
def hits (f:Family) (y:K→ Coord→E) (H:MvPolynomial Coord (Polynomial k)):=
 locus y f.labels H
theorem site_mem {z:K}:
  z∈sites f y D H↔(z∈f.labels∧eval (y z) (toE D)≠0) ∧
   eval (y z) (toE H)=0:=by
 simp only[sites,locus,rest,mem_filter]
theorem sites_subset (f:Family) (y:K→ Coord→E)
  (D H:MvPolynomial Coord (Polynomial k)):
  sites f y D H⊆hits f y H:=by
 intro z hz
 obtain⟨⟨hz,_⟩,hz'⟩:=site_mem.mp hz
 exact mem_filter.mpr ⟨hz,hz'⟩
theorem sites_one (f:Family) (y:K→ Coord→E) (H:MvPolynomial Coord (Polynomial k)):
  sites f y 1 H=hits f y H:=by
 simp[sites,rest,hits]
theorem sum_rest (f:Family) (y:K→ Coord→E) (D:MvPolynomial Coord (Polynomial k)):
  (hits f y D).card+(rest f y D).card=f.labels.card:=
 (card_filter_add_card_filter_not (fun z=>eval (y z) (toE D)=0))
structure Reserve (f:Family) (y:K→ Coord→E)
  (R D:MvPolynomial Coord (Polynomial k)) (W:Trial):Prop where
 divides:D∣R
 prior:Prior (toE D) f.labels y 148213 63000 W.r W.t W.z
structure Excess (f:Family) (y:K→ Coord→E)
  (R D H:MvPolynomial Coord (Polynomial k)) (W:Trial):Prop extends Atom R H where
 joint:D*H∣R
 large:W.price (index H)<(sites f y D H).card
theorem Seed.search (h:Seed f y R) (g:Setup f y) (hd:D∣R)
  (hl:97+W.price (40-index D)<(rest f y D).card):
  ∃H,Excess f y R D H W:=by
 obtain⟨F,rfl⟩:=hd
 have hn:=h.ne
 have ht:=right_ne_zero_of_mul hn
 have hx:locus y (rest f y D) F=rest f y D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hd⟩:=mem_filter.mp hz
  have he:=h.vanishes z hz
  rw[map_mul,map_mul] at he
  exact(mul_eq_zero.mp he).resolve_left hd
 have hb:=(degree_factor hn (dvd_mul_left F D)).trans h.degree
 have hi:=h.order
 rw[index_mul (left_ne_zero_of_mul hn) ht] at hi
 have hu:=W.price_mono (show index F≤40-index D by omega)
 by_contra! hh
 have ht':∀H,Atom F H→(locus y (rest f y D) H).card≤W.price (index H):=by
  intro H hH
  apply le_of_not_gt
  intro he
  exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
   mul_dvd_mul_left _ hH.divides,he⟩
 have hm:=spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
 rw[hx] at hm
 exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))
end
section
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f:Family} {y:K→ Coord→E} {T S₀:Finset K}
 {W:Trial} {D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433] [Infinite E]
def Offset (b u n z:ℕ):=
 slice b u 148213 63000<((z:ℚ)+1)*((n:ℚ)-discard b u)
structure Rich (f:Family) (y:K→ Coord→E) (R H:MvPolynomial Coord (Polynomial k))
  (n:ℕ):Prop extends Atom R H where
 full:Full f y (toE H) H.totalDegree (index H) (hits f y H)
 large:n<(hits f y H).card
namespace Excess
variable (h:Excess f y R D H W)
include h
theorem incidence:
  Incidence f y (toE H) H.totalDegree (index H) (sites f y D H):=
 ⟨h.typeCap,fun _ hx=>(site_mem.mp hx).1.1,
  card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.large),fun _ hx=>(site_mem.mp hx).2⟩
theorem coprime:IsRelPrime (toE D) (toE H):=
 h.incidence.coprime (fun _ hx=>(site_mem.mp hx).1.2)
theorem focus (g:Concrete k f y) (hr:Seed f y R) (hw:W.Checked)
  (hd:Reserve f y R D W):
  Rich f y R H (W.price (index H))∧H.totalDegree≤W.limit (index H):=by
 have hx:=(degree_factor hr.ne h.joint).trans hr.degree
 have ht:=(index_factor hr.ne h.joint).trans hr.order
 have hn:=ne_zero_of_dvd_ne_zero hr.ne hd.divides
 rw[totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
 rw[index_mul hn h.prime.ne_zero] at ht
 have hb:=hd.prior.degree
 have hu:=hd.prior.index
 rw[base_degree] at hb
 rw[base_index] at hu
 obtain⟨hf,_,hl⟩:=hw.focus g h.incidence hd.prior
  (fun _ hx=>(site_mem.mp hx).1.2) h.positive (by omega) (by omega)
  (h.toAtom.box hr) (by decide) h.large.le
 have he:=sites_subset f y D H
 exact⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
  fun _ hz=>(mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
  h.large.trans_le (card_le_card he)⟩,hl⟩
end Excess
namespace Rich
variable (h:Rich f y R H n)
include h
theorem prior (g:Setup f y) {z:ℕ} (ho:Offset H.totalDegree (index H) n z):
  Prior (toE H) f.labels y 148213 63000 H.totalDegree (index H) z:=by
 apply h.full.prior g
 exact lt_of_lt_of_le ho (mul_le_mul_of_nonneg_left
  (sub_le_sub (Nat.cast_le.mpr h.large.le) le_rfl) (by positivity))
theorem reserve (g:Setup f y) (hb:W.r≤H.totalDegree) (hu:W.t≤ index H)
  (ho:Offset H.totalDegree (index H) n W.z):Reserve f y R H W:=
 ⟨h.divides,(h.prior g ho).narrow le_rfl le_rfl hb hu le_rfl⟩
end Rich
end
section
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f:Family} {y:K→ Coord→E} {T S₀:Finset K}
 {W:Trial} {D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433] [Infinite E]
def target:ℕ:=10000000000000000
theorem Seed.retry (h:Seed f y R) (g:Setup f y) (hd:D∣R)
  (hl:(hits f y D).card+97+W.price (40-index D)<target):
  ∃H,Excess f y R D H W:=by
 apply h.search g hd
 have he:=sum_rest f y D
 rw[←h.count] at he
 unfold target at hl
 omega
theorem Reserve.one (f:Family) (y:K→ Coord→E)
  (R:MvPolynomial Coord (Polynomial k)) (h₁:W.r=0) (h₂:W.t=0):
  Reserve f y R 1 W:=by
 refine⟨one_dvd _,?_⟩
 rw[map_one,h₁,h₂]
 exact Prior.none ..
theorem Excess.reserve {V:Trial}
  (h:Excess f y R D H W)
  (g:Setup f y) (hD:Rich f y R D n) (hH:Rich f y R H m)
  (hb:V.r≤D.totalDegree+H.totalDegree) (hu:V.t≤ index D+index H)
  (ho:Offset D.totalDegree (index D) n V.z)
  (he:Offset H.totalDegree (index H) m V.z):
  Reserve f y R (D*H) V:=by
 refine⟨h.joint,?_⟩
 rw[map_mul]
 exact((hD.prior g ho).two (hH.prior g he) h.coprime).narrow le_rfl le_rfl hb hu le_rfl
theorem Seed.retry_two {V:Trial}
  (hr:Seed f y R) (g:Setup f y)
  (h:Excess f y R D H W) (hD:Rich f y R D n)
  (hl:(hits f y D).card≤ i) (hh:(hits f y H).card≤j)
  (he:i+j+97+V.price (40-index D-index H)<target):
  ∃G,Excess f y R (D*H) G V:=by
 apply hr.retry g h.joint
 rw[hits,locus_mul,index_mul hD.prime.ne_zero h.prime.ne_zero,←Nat.sub_sub]
 have hb:=(card_union_le (hits f y D) (hits f y H)).trans (Nat.add_le_add hl hh)
 unfold hits at hb
 omega
end
end Scalar7109.Raw
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
open Aster71
noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def graphSpeed(b u:ℕ):=max (b-1) (u-2)
structure GraphStop(b u n:ℕ) (both:Bool):Prop where
 low:3≤u
 high:u≤5
 degree:b≤18
 main:522700000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u≤n
 mixed:both=true→u=5 →
   522700000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u≤n
def mixedLead(L:Type)[Field L][Algebra (Polynomial k) L]
  (H:MvPolynomial Coord (Polynomial k)):=
 pderiv 2 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial k) L) H))≠0
namespace Rich
variable(h:Rich f y R H m)
include h
theorem graph{both:Bool}(g:Concrete k f y)(hr:Seed f y R)
  (hx:GraphStop H.totalDegree (index H) n both)
  (hb:mixedLead E H→ both=true):(hits f y H).card≤n:=by
 let u:=index H
 let b:=H.totalDegree
 let A:=((n:ℚ)-discard b u)/522700000000000
 have hu:3≤u:=hx.low
 have hu':u≤5:=hx.high
 have h₀:b≤18:=hx.degree
 have h₁:firstCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by
  unfold A b u
  linarith only[hx.main]
 have h₂ (hd:pderiv 2 (pderiv 3 (toE H))≠0) (hv:3≤u-2):
   secondCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by
  unfold A b u
  linarith only[hx.mixed (hb hd) (show u=5 by omega)]
 have ht:=h.full.graph_count g (h.toAtom.short hr)
  (show u=u-2+2 by omega) (show graphSpeed b u≤17 by unfold graphSpeed;clear * - hu hu' h₀; omega)
  (by omega) (by omega) (by change b≤_;unfold graphSpeed;clear * - hu hu' h₀; omega) (le_max_right ..) h₁ h₂
 apply Nat.cast_le (α:=ℚ) |>.mp
 exact ht.trans_eq (by unfold A b u;ring)
theorem reject(g:Concrete k f y)(hr:Seed f y R)
  (hx:GraphStop H.totalDegree (index H) m true):False:=
 h.large.not_ge (h.graph g hr hx (fun _=>rfl))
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
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def primary:Trial:=⟨2499,0,0,0,[16,13,8]⟩
def possible(W:Trial)(b u:ℕ):=
 3≤u∧u≤40∧u≤3*b∧b≤W.limit u
theorem Rich.possible(h:Rich f y R H n)(hr:Seed f y R)
  (hw:H.totalDegree≤W.limit (index H)):
  possible W H.totalDegree (index H):=
 ⟨h.full.low,h.toAtom.bound hr,index_le_degree _,hw⟩
def Favored(f:Family)(y:K→ Coord→E)(R H:MvPolynomial Coord (Polynomial k)):=
 index H≤4→ ∀G,Atom R G→5≤ index G →
  (hits f y G).card≤primary.price (index G)
structure Leader(f:Family) (y:K→ Coord→E) (R H:MvPolynomial Coord (Polynomial k))
  : Prop extends Rich f y R H (primary.price (index H)) where
 cap:possible primary H.totalDegree (index H)
 choice:Favored f y R H
theorem Seed.initial(hr:Seed f y R)(g:Setup f y):
  ∃H,Excess f y R 1 H primary:=by
 apply hr.retry g (one_dvd _)
 have he:hits f y (1:MvPolynomial Coord (Polynomial k))= ∅ :=
  locus_unit isUnit_one _ _
 rw[he,card_empty]
 exact lt_of_le_of_lt (Nat.add_le_add_left
  (primary.price_mono (Nat.sub_le 40 _)) _) (by decide)
theorem Seed.select(hr:Seed f y R)(g:Concrete k f y)(hp:primary.Checked):
  ∃H,Leader f y R H:=by
 have hh:∃H,Excess f y R 1 H primary∧Favored f y R H:=by
  by_cases hn:∃H,Excess f y R 1 H primary∧5≤ index H
  · obtain⟨H,h₁,h₂⟩:=hn
    exact⟨H,h₁,fun h=>False.elim (by omega)⟩
  obtain⟨H,hH⟩:=hr.initial g.toSetup
  refine⟨H,hH,fun _ G hG hg=>le_of_not_gt fun he=> ?_⟩
  exact hn ⟨G,⟨hG,by simpa using hG.divides,by rwa[sites_one]⟩,hg⟩
 obtain⟨H,hH,hc⟩:=hh
 obtain⟨h₁,h₂⟩:=hH.focus g hr hp (Reserve.one _ _ _ rfl rfl)
 exact⟨H,h₁,h₁.possible hr h₂,hc⟩
end
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
variable{V:Trial}{e v j₀:ℕ}
structure Pair(W V:Trial) (b u n e v:ℕ):Prop where
 degree:V.r≤b+e
 order:V.t≤u+v
 first:Offset b u (primary.price u) V.z
 second:Offset e v (W.price v) V.z
 fee:∃m:ℕ,n+m+97+V.price (40-u-v)<target ∧
  (GraphStop e v m true∨u≤4∧5≤v∧primary.price v≤ m)
structure Cascade(W V:Trial) (b u n:ℕ):Prop where
 degree:W.r≤b
 order:W.t≤u
 initial:Offset b u (primary.price u) W.z
 need:n+97+W.price (40-u)<target
 candidates:∀e v,possible W e v→GraphStop e v (W.price v) true∨Pair W V b u n e v
 last:∀e v,possible V e v→GraphStop e v (V.price v) true
namespace Leader
variable(h:Leader f y R H)(hr:Seed f y R)
include h hr
theorem second_fee(g:Concrete k f y)
  (hg:Rich f y R G (W.price (index G)))
  (hp:Pair W V H.totalDegree (index H) n G.totalDegree (index G)):
  ∃m:ℕ,(hits f y G).card≤ m ∧
   n+m+97+V.price (40-index H-index G)<target:=by
 obtain⟨m,hm,hg'⟩:=hp.fee
 refine⟨m,?_,hm⟩
 rcases hg' with he|⟨hu,hv,he⟩
 · exact hg.graph g hr he (fun _=>rfl)
 exact(h.choice hu G hg.toAtom hv).trans he
theorem accumulate(g:Concrete k f y)(hw:W.Checked)(hv:V.Checked)
  (hc:Cascade W V H.totalDegree (index H) n):Rich f y R H n:=by
 refine⟨h.toAtom,h.full,lt_of_not_ge fun hn=> ?_⟩
 have hd:=h.toRich.reserve g.toSetup hc.degree hc.order hc.initial
 obtain⟨G,hG⟩:=hr.retry g.toSetup h.divides
  (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 97) _) hc.need)
 obtain⟨hg,hg'⟩:=hG.focus g hr hw hd
 rcases hc.candidates _ _ (hg.possible hr hg') with he|hp
 · exact hg.reject g hr he
 obtain⟨m,hm,hl⟩:=h.second_fee hr g hg hp
 have hd':=hG.reserve g.toSetup h.toRich hg hp.degree hp.order hp.first hp.second
 obtain⟨Q,hQ⟩:=hr.retry_two g.toSetup hG h.toRich hn hm hl
 obtain⟨hq,hq'⟩:=hQ.focus g hr hv hd'
 exact hq.reject g hr (hc.last _ _ (hq.possible hr hq'))
end Leader
end
end Scalar7109.Raw
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
section
def hv(b u s:ℕ):=
 let v:=vRate u
 (120*b*v+18*u*s-220*u*v)*v^2
def mv(b u s a w:ℕ):=
 let v:=vRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
def fee(b u a w:ℕ):=117717^2*mv b u (originRate b u) a w
theorem hv_eq(hs:33*vRate u≤ s)(b:ℕ):(hv b u s:ℚ)=costH b u s:=by
 have he:220*u*vRate u≤120*b*vRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*vRate u),Nat.zero_le (b*vRate u)]
 unfold hv costH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem mv_eq(hs:33*vRate u≤ s)(b a w:ℕ):
  (mv b u s a w:ℚ)=costM b u s a w:=by
 have he:220*u*w*vRate u≤20*vRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*vRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*vRate u)]
 unfold mv costM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem fee_eq(b u a w:ℕ):(fee b u a w:ℚ)=720*slice b u a w:=by
 rw[fee,Nat.cast_mul,mv_eq (show 33*vRate u≤originRate b u from le_max_left ..),Layers.slice]
 push_cast
 ring
def Below(b u a w n:ℕ):=fee b u a w<720*n
def Ahead(b u n z:ℕ):=
 fee b u 148213 63000+(z+1)*fee b u b u<(z+1)*720*n
instance:Decidable (Below b u a w n):=by unfold Below;infer_instance
instance:Decidable (Ahead b u n z):=by unfold Ahead;infer_instance
theorem Below.sound(h:Below b u a w n):slice b u a w<n:=by
 have he:(fee b u a w:ℚ)<720*n:=by exact_mod_cast (show fee b u a w<720*n from h)
 rw[fee_eq] at he
 linarith only[he]
theorem Ahead.sound(h:Ahead b u n z):Offset b u n z:=by
 have he:(fee b u 148213 63000:ℚ)+((z:ℚ)+1)*fee b u b u<((z:ℚ)+1)*720*n:=by
  unfold Ahead at h
  exact_mod_cast h
 rw[fee_eq,fee_eq] at he
 unfold Offset Layers.discard
 linarith only[he]
end
section
def graphI(b u n:ℕ)(both:Bool):=
 let s:=graphSpeed b u
 let v:=u-2
 3≤u∧u≤5∧b≤18 ∧
 522700000000000*180*(6*s*v^2)+fee b u b u ≤
  720*n+522700000000000*180*(3*v^3) ∧
 (both=true→u=5 →
  522700000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
   720*n+522700000000000*180*((2*v-1)*(3*v^2)))
instance {both:Bool}:Decidable (graphI b u n both):=by
 unfold graphI
 dsimp only
 infer_instance
theorem graph_cleared{p q:ℕ}
  (h:522700000000000*180*p+fee b u b u≤720*n+522700000000000*180*q):
  522700000000000*(((p:ℚ)-q)/4)+Layers.discard b u≤n:=by
 have he:(522700000000000:ℚ)*180*p+fee b u b u≤720*n+522700000000000*180*q:=by
  exact_mod_cast h
 rw[fee_eq] at he
 unfold Layers.discard
 linarith only[he]
theorem graph_sound{both:Bool}(h:graphI b u n both):
  GraphStop b u n both:=by
 obtain⟨hu,hv,hb,h₁,h₂⟩:=h
 refine⟨hu,hv,hb,?_,fun he hs=> ?_⟩
 · have ht:=graph_cleared h₁
   push_cast at ht
   exact ht
 have ht:=graph_cleared (h₂ he hs)
 push_cast at ht
 rw[Nat.cast_sub (by clear * - hs; omega:1≤2*(u-2))] at ht
 push_cast at ht
 unfold secondCost
 linarith only[ht]
def projectedI(b u s v n:ℕ)(hit:Bool):=
 let w:=if hit then (3:ℕ) else 2
 stripFee s v*((6*u+6*w*b)*v+12*u*w*s)*v <
  36*n+stripFee s v*(11*u*w*v)*v
instance {hit:Bool}:Decidable (projectedI b u s v n hit):=by
 unfold projectedI
 dsimp only
 infer_instance
theorem projected_sound{hit:Bool}(h:projectedI b u s v n hit):
  Scalar7109.Census.projectedCost b u s v hit<n:=by
 let w:=if hit then (3:ℕ) else 2
 have ht:(stripFee s v:ℚ)*((6*u+6*w*b)*v+12*u*w*s)*v <
   36*n+stripFee s v*(11*u*w*v)*v:=by
  unfold projectedI at h
  dsimp only at h
  exact_mod_cast h
 unfold Scalar7109.Census.projectedCost
 dsimp only
 unfold w at ht
 linarith only[ht]
end
end Scalar7109.Tests
end
open Aster71
section
noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
section
def check(p:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>p n && check p n
theorem checked{p:ℕ→Bool}(h:check p n=true)(hi:i<n):p i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[check,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · exact h.1
  exact ih h.2 he
def limits(W:Trial)(p:ℕ→ℕ→Bool):=
 check (fun i=>
  let u:=i+3
  check (fun j=>if u≤3*(j+1) then p (j+1) u else true) (W.limit u)) 40
theorem limits_sound{p:ℕ→ℕ→Bool}(h:limits W p=true)
  (ha:possible W b u):p b u=true:=by
 obtain⟨hu,hv,ht,hb⟩:=ha
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 obtain⟨j,rfl⟩:∃j,b=j+1:=⟨b-1,by clear * - hu hv ht; omega⟩
 have hh:=checked h (show i<40 by omega)
 have he:=checked hh (show j<W.limit (i+3) from hb)
 exact(ite_eq_left ht).symm.trans he
def checkProjection(W:Trial):=
 check (fun i=>
  let u:=i+1
  [false,true].all (fun hit=>
   let s:=2*(W.width u hit-1)
   let v:=W.spanV u hit
   decide (v<s∧projectedI (W.width u hit) u s v (W.price u) hit))) (40-W.t)
theorem projection_sound(h:checkProjection W=true)
  (hu:0<u)(hv:u+W.t≤40):
  ∀hit:Bool,W.spanV u hit<2*(W.width u hit-1) ∧
  Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit<W.price u:=by
 obtain⟨i,rfl⟩:∃i,u=i+1:=⟨u-1,by omega⟩
 have hh:=checked h (show i<40-W.t by omega)
 intro hit
 dsimp only at hh
 have ha:=List.all_eq_true.mp hh hit (by cases hit<;>simp)
 exact⟨(of_decide_eq_true ha).1,projected_sound (of_decide_eq_true ha).2⟩
def pairI(W V:Trial)(b u n a v:ℕ):=
 let burden:=n+97+V.price (40-u-v)
 let m:=target-burden-1
 V.r≤b+a∧V.t≤u+v∧Ahead b u (primary.price u) V.z ∧
  Ahead a v (W.price v) V.z∧burden<target ∧
  (graphI a v m true∨u≤4∧5≤v∧primary.price v≤ m)
instance:Decidable (pairI W V b u n a v):=by
 unfold pairI
 dsimp only
 infer_instance
theorem pair_sound(h:pairI W V b u n a v):Pair W V b u n a v:=by
 obtain⟨hb,ht,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hb,ht,h₁.sound,h₂.sound,target-(n+97+V.price (40-u-v))-1,by omega,?_⟩
 exact h₄.imp_left graph_sound
end
section
def backup:Trial:=⟨1537,2,3,23,[]⟩
def corner:Trial:=⟨901,8,3,23,[]⟩
def sixth:Trial:=⟨833,5,4,62,[]⟩
def medium:Trial:=⟨1035,4,4,28,[]⟩
def fifth:Trial:=⟨857,2,5,83,[]⟩
def thirdBand:Trial:=⟨810,11,3,38,[]⟩
def upperFourth:Trial:=⟨833,9,4,104,[]⟩
def fifthHigh:Trial:=⟨857,7,5,113,[]⟩
def trials:=[primary,backup,corner,sixth,medium,fifth,thirdBand,upperFourth,fifthHigh]
def Complete:= ∀W∈trials,W.Checked
def cascadeI(W V:Trial)(b u n:ℕ):=
 W∈trials∧V∈trials∧W.r≤b∧W.t≤u∧Ahead b u (primary.price u) W.z ∧
  n+97+W.price (40-u)<target ∧
  limits W (fun e v=>decide (graphI e v (W.price v) true∨pairI W V b u n e v))=true ∧
  limits V (fun e v=>decide (graphI e v (V.price v) true))=true
instance:Decidable (cascadeI W V b u n):=by unfold cascadeI;infer_instance
theorem cascade_sound(h:cascadeI W V b u n)(hc:Complete):
  W.Checked∧V.Checked∧Cascade W V b u n:=by
 obtain⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he=> ?_,fun e v he=> ?_⟩
 · exact(of_decide_eq_true (limits_sound h₃ he)).imp graph_sound pair_sound
 exact graph_sound (of_decide_eq_true (limits_sound h₄ he))
def reserveFor(b u:ℕ):=
 if u=3∧8≤b then corner else if u=4∧b=4 then medium else backup
def scalarCap(b u:ℕ):=
 target-98-(reserveFor b u).price (40-u)
def doneI(b u:ℕ):=
 (b=10∧u=4)∨(b=11∧u=4)∨(b=5∧u=5)∨(b=6∧u=5)∨(b=12∧u=4)∨(b=7∧u=5)∨(b=2∧u=5)∨(b=3∧u=5)∨(b=4∧u=5)∨(b=11∧u=3)∨(b=12∧u=3)∨(b=13∧u=3)∨(b=14∧u=3)∨(b=15∧u=3)∨(b=16∧u=3)∨(b=13∧u=4)∨(b=8∧u=5)∨(b=6∧u=4)∨(b=7∧u=4)∨(b=8∧u=4)∨(b=9∧u=4)∨(b=5∧u=4)∨graphI b u (primary.price u) true ∨
  (cascadeI (reserveFor b u) backup b u (scalarCap b u)∧graphI b u (scalarCap b u) true)
instance:Decidable (doneI b u):=by unfold doneI;infer_instance
def finalI(b u:ℕ):Bool:=decide (doneI b u)
theorem allocation_table:limits primary finalI=true:=by decide+kernel
theorem allocation_done(ha:possible primary b u):doneI b u:=by
 exact of_decide_eq_true (limits_sound allocation_table ha)
end
end Scalar7109.Tests
section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open Tests
theorem scalar_exclusion(hr:Seed f y R)(g:Concrete k f y)(hc:Complete)
  (grid10:∀H,Rich f y R H 7000000000000000→H.totalDegree=10→index H=4→False)
  (grid:∀H,Rich f y R H 7000000000000000→H.totalDegree=11→index H=4→False)
  (grid5:∀H,Rich f y R H 7000000000000000→H.totalDegree=5→index H=5→False)
  (grid6:∀H,Rich f y R H 7000000000000000→H.totalDegree=6→index H=5→False)
  (grid12:∀H,Rich f y R H 7000000000000000→H.totalDegree=12→index H=4→False)
  (grid7:∀H,Rich f y R H 7000000000000000→H.totalDegree=7→index H=5→False)
  (grid2:∀H,Rich f y R H 7000000000000000→H.totalDegree=2→index H=5→False)
  (grid3:∀H,Rich f y R H 7000000000000000→H.totalDegree=3→index H=5→False)
  (grid4:∀H,Rich f y R H 7000000000000000→H.totalDegree=4→index H=5→False)
  (grid11_3:∀H,Rich f y R H 7000000000000000→H.totalDegree=11→index H=3→False)
  (grid12_3:∀H,Rich f y R H 7000000000000000→H.totalDegree=12→index H=3→False)
  (grid13_3:∀H,Rich f y R H 7000000000000000→H.totalDegree=13→index H=3→False)
  (grid14_3:∀H,Rich f y R H 7000000000000000→H.totalDegree=14→index H=3→False)
  (grid15_3:∀H,Rich f y R H 7000000000000000→H.totalDegree=15→index H=3→False)
  (grid16_3:∀H,Rich f y R H 7000000000000000→H.totalDegree=16→index H=3→False)
  (grid13:∀H,Rich f y R H 7000000000000000→H.totalDegree=13→index H=4→False)
  (grid8_5:∀H,Rich f y R H 7000000000000000→H.totalDegree=8→index H=5→False)
  (grid6_4:∀H,Rich f y R H 7000000000000000→H.totalDegree=6→index H=4→False)
  (grid7_4:∀H,Rich f y R H 7000000000000000→H.totalDegree=7→index H=4→False)
  (grid8:∀H,Rich f y R H 7000000000000000→H.totalDegree=8→index H=4→False)
  (grid9:∀H,Rich f y R H 7000000000000000→H.totalDegree=9→index H=4→False)
  (grid5_4:∀H,Rich f y R H 7000000000000000→H.totalDegree=5→index H=4→False):
  False:=by
 obtain⟨H,h⟩:=hr.select g (hc primary (by decide))
 rcases allocation_done h.cap with ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | h₀ | ⟨h₁,h₂⟩
 · have test:cascadeI upperFourth backup 10 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade upperFourth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid10 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI upperFourth backup 11 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade upperFourth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI fifth backup 5 5 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade fifth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid5 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI fifth backup 6 5 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade fifth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid6 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI upperFourth backup 12 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade upperFourth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid12 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI fifthHigh backup 7 5 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade fifthHigh backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid7 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI fifth backup 2 5 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade fifth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid2 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI fifth backup 3 5 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade fifth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid3 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI fifth backup 4 5 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade fifth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid4 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI thirdBand backup 11 3 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade thirdBand backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid11_3 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI thirdBand backup 12 3 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade thirdBand backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid12_3 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI thirdBand backup 13 3 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade thirdBand backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid13_3 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI thirdBand backup 14 3 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade thirdBand backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid14_3 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI thirdBand backup 15 3 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade thirdBand backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid15_3 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI thirdBand backup 16 3 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade thirdBand backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid16_3 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI upperFourth backup 13 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade upperFourth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid13 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI fifthHigh backup 8 5 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade fifthHigh backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid8_5 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI sixth backup 6 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade sixth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid6_4 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI sixth backup 7 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade sixth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid7_4 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI sixth backup 8 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade sixth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid8 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI upperFourth backup 9 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade upperFourth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid9 H (h.accumulate hr g hw hv plan) hb hu
 · have test:cascadeI sixth backup 5 4 7000000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=cascade_sound test hc
   have plan:Cascade sixth backup H.totalDegree (index H) 7000000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid5_4 H (h.accumulate hr g hw hv plan) hb hu
 · exact h.toRich.reject g hr (graph_sound h₀)
 obtain⟨hw,hv,hh⟩:=cascade_sound h₁ hc
 have hrich:=h.accumulate hr g hw hv hh
 exact hrich.reject g hr (graph_sound h₂)
end Scalar7109.Raw
end
section
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
theorem complete_projection(ht:trials.all checkProjection=true)(hw:W∈trials):
  ∀u:ℕ,0<u→u+W.t≤40 →
   ∀hit:Bool,W.spanV u hit<2*(W.width u hit-1) ∧
   Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit<W.price u:=
 fun _ hu hv=>projection_sound (List.all_eq_true.mp ht W hw) hu hv
end Scalar7109.Tests
end
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def ramp(m s n:ℕ):=
 let j:=min n (m/s+1)
 (2*j*m-j*(j-1)*s)/2
theorem ramp_raw(m s n:ℕ)(h:∀i:ℕ,i<n→i*s≤ m):
  (2*n*m-n*(n-1)*s)/2= ∑i∈range n,(m-i*s):=by
 have he:(∑i∈range n,(m-i*s))+(∑i∈range n,i)*s=n*m:=by
  rw[sum_mul,←sum_add_distrib]
  conv_rhs=>rw[←card_range n,←smul_eq_mul,←sum_const]
  exact sum_congr rfl (fun i hi=>Nat.sub_add_cancel (h i (mem_range.mp hi)))
 have hf:=congrArg (fun z=>z*s) (sum_range_id_mul_two n)
 have hg:2*n*m=2*(∑i∈range n,(m-i*s))+n*(n-1)*s:=by
  linarith only[he,hf]
 rw[hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
theorem ramp_eq(hs:0<s)(m n:ℕ):
  ramp m s n= ∑i∈range n,(m-i*s):=by
 let j:=min n (m/s+1)
 have he (i:ℕ):i<j↔i<n∧i*s≤ m:=by
  rw[show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
 refine(ramp_raw m s j (fun i hi=>((he i).mp hi).2)).trans ?_
 refine sum_subset (range_mono (min_le_left ..)) fun i hi hn=> ?_
 rw[mem_range] at hi hn
 rw[he] at hn
 omega
theorem cut_range(f:ℕ→ℕ)(hl:l≤ m)(hm:m≤n):
  ∑i∈range n,f i=((∑i∈range l,f i)+(∑i∈range (m-l),f (l+i)))+
   ∑i∈range (n-m),f (m+i):=by
 rw[←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Koala73.Geometry.Halyard71
def rowCols(a d n b c r:ℕ):=
 ramp (n-(b+c+r)*d) d (a+1-(b+c+r))
end
end Scalar7109.Contact
end
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
open Aster71
section
noncomputable section
open Aster71
namespace Scalar7109.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Above the base degrees retain a nonincreasing cap on the last three exponents.
At a fixed degree this is equivalent to reserving a minimum first exponent.
This condition is preserved under translations in the first variable. -/
def topCap(n:ℕ):=
 if n≤85 then 37 else if n≤87 then 35 else if n≤89 then 33 else if n≤91 then 31 else if n≤93 then 29 else if n≤95 then 27 else 25
theorem top_anti:Antitone topCap:=by
 intro i j hij
 unfold topCap
 split_ifs<;>omega
def offset (n : ℕ) := if n ≤ 83 then 0 else n-topCap n
def headroom(n g:ℕ):Prop:=n≤83∨g≤topCap n
instance:Decidable (headroom n m):=by unfold headroom;infer_instance
def tiles:=(entries 97 40 11).filter
 (fun x=>x 2+x 3≤17∧headroom x.degree (x 1+x 2+x 3))
theorem tile:x∈tiles↔x.degree≤97∧ord x≤40 ∧
  x 3≤11∧x 2+x 3≤17∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Aster71.Tickets.Joint.fee 40 11 17 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem keys_card(m:ℕ):(keys m).card=bill m:=by
 simp[keys,card_sigma,bill]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound(α:k)(m:ℕ):
  finrank k (targets α m)≤bill m:=by
 rw[targets,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem key_mem(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤97)(hw:b+2*c+3*d≤40)
  (hd:d≤11)(hc:c+d≤17)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold headroom at htop
  split<;>omega
 let J:=unitJet α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[project_zero]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
   change lineX α^m∣ _ at hh
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤40→d≤11→c+d≤17 →
   h<Aster71.Tickets.Joint.fee 40 11 17 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤83∨i=q-topCap q:=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       clear * - ha he this; omega
      have hq:q≤97:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤97 by omega,hw,hd,hc,he'⟩
    rw[charge,deg_eq]
    change h<Aster71.Tickets.Joint.fee 40 11 17 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Aster71.Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤97)(hw:b+2*c+3*d≤40)
  (hd:d≤11)(hc:c+d≤17)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤97)(hw:b+2*c+3*d≤40)
  (hd:d≤11)(hc:c+d≤17)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤97) hw hd hc
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (top_anti (by omega))))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem mono_tile(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,hc,htop⟩:=tile.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 rw[deg_eq] at htop
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def availability(d n:ℕ)(x:Shape):=
 n-d*x.degree
def collect(k:Type)[Field k](d n:ℕ):=
 seriesSpace k tiles (availability d n)
def heightSum(d n:ℕ):= ∑x∈tiles,availability d n x
instance collect_finite:Module.Finite k (collect k d n):=Aster71.Contact.space_finite
theorem collect_physical:collect k d n≤physical k 97 40 11 d n:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 refine⟨(mem_filter.mp ha).1,?_⟩
 exact hb
theorem collected(α β:k)(m d n:ℕ):
  (collect k d n).map (channel α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (series_mem.mp hF x hx).1 _
theorem estimate[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  heightSum d n≤Fintype.card ι*bill m+finrank k (vault pin msg m 97 40 11 d n⊓collect k d n:Submodule k (Form k)):=by
 rw[show heightSum d n=finrank k (collect k d n) from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=(vault pin msg m 97 40 11 d n⊓collect k d n)) (fun i=>channel (pin i) (msg i) m)
  (fun G hG he=>⟨mem_vault.mpr
   ⟨collect_physical hG,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩,hG⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
theorem pick_tile[Fintype ι](pin msg:ι→k)(hh:Fintype.card ι*bill m<heightSum d n):
  ∃F∈(vault pin msg m 97 40 11 d n⊓collect k d n),F≠0:=by
 by_contra! he
 have hz:(vault pin msg m 97 40 11 d n⊓collect k d n)= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 have ht:=estimate pin msg m d n
 rw[hz,finrank_bot,Nat.add_zero] at ht
 exact hh.not_ge ht
end Scalar7109.Contact.JointSeed
end
end
noncomputable section
open Aster71
namespace Scalar7109.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical
section
/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp(m n r f u:ℕ):=
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 ramp m 4 l+ramp (m-r-3*l) 3 (h-l) +
  ramp (m-(f+r)-2*h) 2 (j-h)+ramp (m-u-j) 1 (n-j)
theorem by_ranges(m n r f u:ℕ)(hr:r≤f)(l h j:ℕ)
  (hl:l≤h)(hh:h≤j)(hj:j≤n)
  (el:∀a,a<n→(a<l↔a≤r∧3*a≤u))
  (eh:∀a,a<n→l≤a→(a<h↔a≤f∧2*a≤u-r))
  (ej:∀a,a<n→h≤a→(a<j↔a≤u-(f+r))):
  ramp m 4 l+ramp (m-r-3*l) 3 (h-l) +
   ramp (m-(f+r)-2*h) 2 (j-h)+ramp (m-u-j) 1 (n-j) =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 rw[ramp_eq Dp,ramp_eq Dp,ramp_eq Dp,ramp_eq Dp]
 conv_rhs=>rw[←Nat.add_sub_of_le hj,sum_range_add,cut_range _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   obtain⟨h1,h2⟩:=(el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
   rw[min_eq_left (show 3*i≤2*i+r by omega),
    min_eq_left (le_min (show 3*i≤ i+f+r by omega) h2)]
   clear * -; omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:l+i<n:=by omega
   have h1:=mt (el (l+i) hn).mpr (by omega)
   obtain⟨h2,h3⟩:=(eh (l+i) hn (by omega)).mp (by omega)
   rw[min_eq_right (show 2*(l+i)+r≤3*(l+i) by clear * - h1 h3; omega),
    min_eq_left (le_min (show 2*(l+i)+r≤l+i+f+r by omega) (show 2*(l+i)+r≤u by clear * - h1 h3; omega))]
   clear * -; omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:h+i<n:=by omega
   have h1:=mt (el (h+i) hn).mpr (by omega)
   have h2:=mt (eh (h+i) hn (by omega)).mpr (by omega)
   have h3:=(ej (h+i) hn (by omega)).mp (by clear * - hh hi h1 h2; omega)
   rw[min_eq_left (show h+i+f+r≤u by clear * - hr h2 h3; omega),
     min_eq_right (le_min (show h+i+f+r≤3*(h+i) by omega) (show h+i+f+r≤2*(h+i)+r by clear * - h2 h3; omega))]
   clear * -; omega
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 have hn:j+i<n:=by omega
 have h1:=mt (el (j+i) hn).mpr (by omega)
 have h2:=mt (eh (j+i) hn (by omega)).mpr (by omega)
 have h3:=mt (ej (j+i) hn (by omega)).mpr (by omega)
 rw[min_eq_right (show u≤j+i+f+r by omega),
   min_eq_right (le_min (show u≤3*(j+i) by omega) (show u≤2*(j+i)+r by clear * - hr h2 h3; omega))]
 clear * -; omega
theorem clipped_eq(m n r f u:ℕ)(hr:r≤f):
  clippedRamp m n r f u =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 have hl:l≤h:=le_min (min_le_left ..) (le_max_left ..)
 have hh:h≤j:=le_min (min_le_left ..) (le_max_left ..)
 have hj:j≤n:=min_le_left ..
 have el (a:ℕ) (ha:a<n):a<l↔a≤r∧3*a≤u:=by
  unfold l
  rw[lt_min_iff,and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have eh (a:ℕ) (ha:a<n) (hb:l≤a):a<h↔a≤f∧2*a≤u-r:=by
  unfold h
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have ej (a:ℕ) (ha:a<n) (hb:h≤a):a<j↔a≤u-(f+r):=by
  unfold j
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
 exact by_ranges m n r f u hr l h j hl hh hj el eh ej
def baseFee(m b c d:ℕ):=
 let s:=40-(b+2*c+3*d)
 let f:=17-(c+d)
 let r:=min (11-d) f
 let u:=min (Aster71.Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 clippedRamp m (84-(b+c+d)) r f u
theorem base_eq(m b c d:ℕ):
  baseFee m b c d= ∑i∈range (84-(b+c+d)),Aster71.Tickets.Joint.fee 40 11 17 m i b c d:=by
 dsimp only[baseFee]
 rw[clipped_eq _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[Aster71.Tickets.Joint.fee,Aster71.Tickets.Joint.saved,Aster71.Tickets.pairedGain,Aster71.Tickets.gain]
 simp only[min_assoc,min_comm,min_left_comm]
end
section
abbrev ExtraFn:=ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
def chunk(extra:ExtraFn)(b c d n v l:ℕ):=
 if b+c+d≤v then extra b c d n v l else 0
def clipped(base:ℕ→ℕ→ℕ→ℕ)(extra:ExtraFn)(b c d:ℕ):=
 if c+d≤17 then
  base b c d +
   chunk extra b c d 84 37 2 +
   chunk extra b c d 86 35 2 +
   chunk extra b c d 88 33 2 +
   chunk extra b c d 90 31 2 +
   chunk extra b c d 92 29 2 +
   chunk extra b c d 94 27 2 +
   chunk extra b c d 96 25 2
 else 0
def validSegment(n v l:ℕ):Prop:=v≤n∧83<n∧ ∀j<l,topCap (n+j)=v
def extendsRows(F:Shape→ℕ)(extra:ExtraFn):Prop:=
 ∀b c d n v l,validSegment n v l→ b+c+d≤v →
  extra b c d n v l= ∑j∈range l,F (vec (n-(b+c+d)+j) b c d)
theorem count_rows(F:Shape→ℕ)(base:ℕ→ℕ→ℕ→ℕ)(extra:ExtraFn)
  (hs:∀b c d,base b c d= ∑i∈range (84-(b+c+d)),F (vec i b c d))
  (he:extendsRows F extra):
  rows 40 11 (clipped base extra)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine rows_eq fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[deg_eq];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤17
 · simp only[hc,true_and,ite_true]
   have each (n v l:ℕ) (ok:validSegment n v l):
     chunk extra b c d n v l =
      ∑j∈range l,if headroom (n-(b+c+d)+j+b+c+d) (b+c+d)
       then F (vec (n-(b+c+d)+j) b c d) else 0:=by
    have hn:=ok.2.1
    have cond (j:ℕ) (hj:j∈range l):
      headroom (n-(b+c+d)+j+b+c+d) (b+c+d)↔b+c+d≤v:=by
     rw[headroom,show n-(b+c+d)+j+b+c+d=n+j by omega,ok.2.2 j (mem_range.mp hj)]
     omega
    by_cases hv:b+c+d≤v
    · rw[chunk,ite_eq_left hv,he b c d n v l ok hv]
      refine sum_congr rfl fun j hj=> ?_
      rw[ite_eq_left ((cond j hj).mpr hv)]
    rw[chunk,ite_eq_right hv]
    symm
    refine sum_eq_zero fun j hj=> ?_
    rw[ite_eq_right (mt (cond j hj).mp hv)]
   rw[show 97+1-(b+c+d)=96-(b+c+d)+2 by omega,sum_range_add,
     show 96-(b+c+d)=94-(b+c+d)+2 by omega,sum_range_add,
     show 94-(b+c+d)=92-(b+c+d)+2 by omega,sum_range_add,
     show 92-(b+c+d)=90-(b+c+d)+2 by omega,sum_range_add,
     show 90-(b+c+d)=88-(b+c+d)+2 by omega,sum_range_add,
     show 88-(b+c+d)=86-(b+c+d)+2 by omega,sum_range_add,
     show 86-(b+c+d)=84-(b+c+d)+2 by omega,sum_range_add]
   refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
   · rw[hs]
     refine sum_congr rfl fun i hi=> ?_
     rw[mem_range] at hi
     rw[ite_eq_left (show headroom (i+b+c+d) (b+c+d) from Or.inl (by omega))]
   · exact each 84 37 2 (by unfold validSegment;decide)
   · rw[show 84-(b+c+d)+2=86-(b+c+d) by omega]
     exact each 86 35 2 (by unfold validSegment;decide)
   · rw[show 84-(b+c+d)+2+2=88-(b+c+d) by omega]
     exact each 88 33 2 (by unfold validSegment;decide)
   · rw[show 84-(b+c+d)+2+2+2=90-(b+c+d) by omega]
     exact each 90 31 2 (by unfold validSegment;decide)
   · rw[show 84-(b+c+d)+2+2+2+2=92-(b+c+d) by omega]
     exact each 92 29 2 (by unfold validSegment;decide)
   · rw[show 84-(b+c+d)+2+2+2+2+2=94-(b+c+d) by omega]
     exact each 94 27 2 (by unfold validSegment;decide)
   · rw[show 84-(b+c+d)+2+2+2+2+2+2=96-(b+c+d) by omega]
     exact each 96 25 2 (by unfold validSegment;decide)
 simp only[hc,false_and,ite_false,sum_const_zero]
def extraFee(m b c d n v l:ℕ):=
 ramp (m-(n-v)-Tickets.Joint.saved 40 11 17 (v-(b+c+d)) b c d) 1 l
def extraCol(p q _ c d n _ l:ℕ):=
 loop (fun i=>q-p*(n+i)) l
theorem fee_rows(m:ℕ):rows 40 11 (clipped (baseFee m) (extraFee m))=bill m:=by
 refine count_rows _ _ _ ?_ ?_
 · intro b c d
   rw[base_eq]
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   rw[charge,deg_eq]
   change _=Tickets.Joint.fee 40 11 17 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
   rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
 intro b c d n v l ok h
 obtain⟨hv,hn,hh⟩:=ok
 rw[extraFee,ramp_eq Dp]
 refine sum_congr rfl fun j hj=> ?_
 rw[charge,deg_eq]
 let i:=n-(b+c+d)+j
 change _=Tickets.Joint.fee 40 11 17 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 have he:offset (i+b+c+d)=n-v+j:=by
  rw[offset,show i+b+c+d=n+j by unfold i;clear * - h hv; omega,ite_eq_right (by omega),hh j (mem_range.mp hj)]
  clear * - hv; omega
 rw[he,show i-(n-v+j)=v-(b+c+d) by unfold i;clear * - h hv; omega,Tickets.Joint.fee]
 clear * -; omega
theorem col_rows{p:ℕ}(hp:0<p)(q:ℕ):
  rows 40 11 (clipped (rowCols 83 p q) (extraCol p q))=heightSum p q:=by
 refine count_rows _ _ _ ?_ ?_
 · intro b c d
   rw[rowCols,ramp_eq hp]
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   rw[availability,deg_eq,←Nat.sub_add_eq]
   change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
   rw[show(b+c+d)*p+i*p=p*(i+b+c+d) by ring]
 intro b c d n v l ok h
 have hv:=ok.1
 rw[extraCol,loop_eq]
 refine sum_congr rfl fun j _=> ?_
 rw[availability,deg_eq]
 change _=q-p*(n-(b+c+d)+j+b+c+d)
 rw[show n-(b+c+d)+j+b+c+d=n+j by clear * - h hv; omega]
end
end Scalar7109.Contact.JointSeed
end
end
section
-- MidSum
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open Finset
open scoped Classical
variable{i j m n r s t y:ℕ}
/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum(h:r≤4*n):
  (r:ℤ)^2≤8 * ∑s∈range n,((r-4*s:ℕ):ℤ) ∧
  8 * ∑s∈range n,((r-4*s:ℕ):ℤ)≤(r:ℤ)^2+8*r:=by
 induction n generalizing r with
 | zero=>
  have:r=0:=by omega
  simp[this]
 | succ n ih=>
  rw[sum_range_succ']
  have hp (s:ℕ):r-4*(s+1)=r-4-4*s:=by omega
  simp only[hp,mul_zero,tsub_zero]
  obtain⟨h₁,h₂⟩:=ih (r:=r-4) (by omega)
  by_cases hr:4≤r
  · rw[Nat.cast_sub hr] at h₁ h₂
    push_cast at h₁ h₂
    constructor<;>linarith
  have hz:r-4=0:=by omega
  simp only[hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
  interval_cases r<;>norm_num
def release(r j s:ℕ):=r-j-4*s
def reserve(y r j s:ℕ):=if y≤ s+j then r-y-4*(s+j-y) else 0
theorem reserve_sum(hy:y≤23600)(hj:j<y):
  (∑s∈range (30000-j),(reserve y r j s:ℤ)) =
   ∑s∈range ((30000-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[reserve,ite_eq_left (by omega),show y-j+s+j-y=s by clear * - hj; omega]
 intro s hs
 rw[mem_range] at hs
 rw[reserve,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower(hy:y≤23600)(hr:24847≤r)(hr':r≤45000)(hj:j<y):
  income y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (30000-j),
   ((release r j s:ℤ)-(reserve y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
 obtain⟨h₁,_⟩:=wedge_sum (r:=r-j) (n:=(30000-j)) (by clear * - hy hr hr' hj; omega)
 obtain⟨_,h₂⟩:=wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by clear * - hy hr hr' hj; omega)
 unfold income release
 have hh:(j:ℤ)≤2*((j/2+1:ℕ):ℤ):=by omega
 have hv:2*((j/2+1:ℕ):ℤ)≤(j:ℤ)+2:=by omega
 have h₃:=mul_le_mul_of_nonneg_left h₁ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₄:=mul_le_mul_of_nonneg_left h₂ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₅:=mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
 have h₆:=mul_le_mul_of_nonneg_right hv
  (show 0≤((r:ℤ)-y)^2+8*((r:ℤ)-y) by
   have:(0:ℤ)≤(r:ℤ)-y:=by omega
   positivity)
 rw[Nat.cast_sub (show j≤r by omega)] at h₃
 rw[Nat.cast_sub (show y≤r by omega)] at h₄
 linarith only[h₃,h₄,h₅,h₆]
/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome(y r l:ℤ):=
 6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
  (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum(y r:ℤ)(l:ℕ):
  12*(∑j∈range l,income y r j)=prefixIncome y r l:=by
 induction l with
 | zero=>simp[prefixIncome]
 | succ l ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold prefixIncome income
  ring
def allIncome(y r n:ℤ):ℤ:=
 let f:=fun i=>prefixIncome y (r+i) y
 6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem total_sum(r y n:ℕ):
  72*(∑i∈range n, ∑j∈range y,income y ((r+i:ℕ):ℤ) j)=allIncome y r n:=by
 induction n with
 | zero=>simp[allIncome]
 | succ i ih=>
  rw[sum_range_succ,mul_add,ih,show(72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
  unfold allIncome prefixIncome
  push_cast
  ring
def notch(i:ℕ):=
 if i<1902 then 20814 else
 if i<3920 then 18852 else
 if i<6082 then 16758 else
 if i<8433 then 14496 else
 if i<11047 then 12004 else
 if i<14065 then 9165 else 5674
theorem notch_hi(i:ℕ):notch i≤23600:=by
 unfold notch
 split_ifs<;>decide
theorem notch_mono:Antitone notch:=by
 intro i j hij
 unfold notch
 split_ifs<;>omega
def gainRow(i:ℕ):= ∑j∈range (notch i),income (notch i) ((24847+i:ℕ):ℤ) j
theorem add_band(a n y:ℕ)(ok:∀i<n,notch (a+i)=y):
  72*(∑i∈range (a+n),gainRow i) =
   72*(∑i∈range a,gainRow i)+allIncome y (24847+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←total_sum]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[gainRow,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem credit:16*18698897990438665334≤ ∑i∈range 17857,gainRow i:=by
 have step0:=add_band 0 1902 20814 (by intro i h;unfold notch;split_ifs<;>omega)
 have step1:=add_band 1902 2018 18852 (by intro i h;unfold notch;split_ifs<;>omega)
 have step2:=add_band 3920 2162 16758 (by intro i h;unfold notch;split_ifs<;>omega)
 have step3:=add_band 6082 2351 14496 (by intro i h;unfold notch;split_ifs<;>omega)
 have step4:=add_band 8433 2614 12004 (by intro i h;unfold notch;split_ifs<;>omega)
 have step5:=add_band 11047 3018 9165 (by intro i h;unfold notch;split_ifs<;>omega)
 have step6:=add_band 14065 3792 5674 (by intro i h;unfold notch;split_ifs<;>omega)
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 rw[show 17857=14065+3792 by decide,step6,
   show 14065=11047+3018 by decide,step5,
   show 11047=8433+2614 by decide,step4,
   show 8433=6082+2351 by decide,step3,
   show 6082=3920+2162 by decide,step2,
   show 3920=1902+2018 by decide,step1,
   show 1902=0+1902 by decide,step0]
 rw[sum_range_zero]
 decide+kernel
theorem total_bound:
  (18698897990438665334:ℤ) ≤
   ∑i∈range 17857, ∑j∈range (notch i), ∑_d∈range (j/2+1), ∑s∈range (30000-j),
    ((release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ)):=by
 have hh:=credit
 unfold gainRow at hh
 have h:=sum_le_sum (s:=range 17857) (fun i hi=>
  sum_le_sum (s:=range (notch i)) (fun j hj=>row_lower (r:=24847+i) (notch_hi i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.ScalarLongCut
end
end
section
-- MidCost
section MidCost
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox:=entries 148213 63000 63000
def headroom(n g:ℕ):=n≤130356∨g≤63000-notch (148213-n)
@[irreducible] def kept:=allBox.filter fun x=>headroom x.degree (x 1+x 2+x 3)
def old(x:Shape):=loss 63000 63000 110060 x
def newFee(x:Shape):=
 if x.degree≤130356 then old x else
 max (old x) (110060-(x 0+3*(63000-notch (148213-x.degree)-(x 1+x 2+x 3))))
def paid(x:Shape):=if x∈kept then newFee x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(paid x:ℤ)
theorem full_cost(x:Shape):110060-(x 0+3*(63000-ord x))≤old x:=by
 rw[ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def gridSet:Finset Tag:=
 (range 17857).sigma fun i=>(range (notch i)).sigma fun j=>
  range (j/2+1) ×ˢ range (30000-j)
def point(i j d s:ℕ):Shape:=
 vec (85213-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint(x:Shape):Tag:=
 ⟨148213-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem box_iff:⟨i,j,d,s⟩∈gridSet↔
  i<17857∧j<(notch i)∧d<j/2+1∧s<(30000-j):=by
 unfold gridSet
 simp only[mem_sigma,mem_product,mem_range]
theorem point_props(hi:i<17857)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (point i j d s).degree=148213-i∧ord (point i j d s)=63000-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j:=by
 have hn:=notch_hi i
 rw[deg_eq,ord_eq]
 change 85213-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=148213-i ∧
  63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
  63000-s-2*j+d+(j-2*d)+d=63000-s-j
 clear * - hi hj hd hs hn; omega
theorem grid_inverse{z:Tag}(hz:z∈gridSet):fromPoint (toPoint z)=z:=by
 rcases z with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 change fromPoint (point i j d s)=_
 have hn:=notch_hi i
 rw[fromPoint,ha,hw]
 change (⟨148213-(148213-i),j-2*d+2*d,d,63000-(63000-s)⟩:Tag)=_
 rw[show 148213-(148213-i)=i by omega,show j-2*d+2*d=j by clear * - hd; omega,
  show 63000-(63000-s)=s by clear * - hi hj hs hn; omega]
theorem mapped:gridSet.image toPoint⊆allBox:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 rw[allBox]
 refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
 have hn:=notch_hi i
 change d≤63000
 clear * - hj hd hn; omega
theorem covered(hx:x∈allBox)(ht:130356<x.degree)
  (hj:x 2+2*x 3<notch (148213-x.degree))(hs:63000-ord x<30000-(x 2+2*x 3)):
  x∈gridSet.image toPoint:=by
 have hn:=notch_hi (148213-x.degree)
 rw[allBox] at hx
 obtain⟨ha,hw,_⟩:=entry.mp hx
 refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by clear * - ht hj hs ha; omega),?_⟩
 simp only[fromPoint,toPoint,point]
 rw[deg_eq,ord_eq]
 rw[deg_eq] at ht ha
 rw[ord_eq] at hs hw
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext j
  fin_cases j<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem off_grid(hx:x∈allBox)(hz:x∉gridSet.image toPoint):
  0≤diff x:=by
 have ho:=full_cost x
 have hw:=(entry.mp (show x∈entries 148213 63000 63000 by rwa[allBox] at hx)).2.1
 rw[diff,paid]
 split
 · rename_i hk
   rw[kept] at hk
   obtain⟨_,hg⟩:=mem_filter.mp hk
   rw[newFee]
   split
   · omega
   rename_i ht
   have h:=fun h₁ h₂=>hz (covered hx (by omega) h₁ h₂)
   have hn:=notch_hi (148213-x.degree)
   unfold headroom at hg
   have he:=deg_eq x
   simp only[ord_eq] at h ho hw
   by_cases hj:x 2+2*x 3<notch (148213-x.degree)
   · have hs:30000-(x 2+2*x 3)≤63000-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     clear * - ht hn he ho hw hj hs; omega
   clear * - ho hw hj; omega
 omega
theorem on_grid(hi:i<17857)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=point_props hi hj hd hs
 have ho:=full_cost (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=85213-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈allBox:=mapped
  (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=notch_hi i
 have hi₀:148213-(148213-i)=i:=by clear * - hi hj hw hj₀ hn; omega
 have hk:point i j d s∈kept↔(notch i)≤ s+j:=by
  rw[kept,mem_filter,headroom,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by clear * - hi hj₀ hn hi₀ h; omega⟩⟩
 rw[diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by clear * - hi ha hi₀ hk; omega:¬148213-i≤130356)]
 by_cases h:(notch i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   clear * - hi hj hw ho hj₀ hn hi₀ hk h; omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 clear * - hi hj ho hj₀ hn hi₀ hk h; omega
theorem cost_drop:
  (18698897990438665334:ℤ)≤ ∑x∈allBox,diff x:=by
 have hh:Set.InjOn toPoint ↑gridSet:=fun x hx y hy h=>
  (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  mapped (fun _ hx hn=>off_grid hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 17857, ∑j∈range (notch i), ∑d∈range (j/2+1), ∑s∈range (30000-j),diff (point i j d s))≤ ∑z∈gridSet,diff (toPoint z) from ?_)
 swap
 · unfold gridSet
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine total_bound.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem charge_drop:
  18698897990438665334 + ∑x∈kept,newFee x≤cost 148213 63000 63000 110060:=by
 have h:=cost_drop
 have hp: ∑x∈allBox,paid x= ∑x∈kept,newFee x:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=paid) (fun x _ hx=>by rw[paid,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,ite_eq_left hx]
 rw[show cost 148213 63000 63000 110060= ∑x∈allBox,old x from by rw[allBox];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end Aster71.Contact.ScalarLongCut
end
end MidCost
section MidBridge
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 130356 then 0 else n-(63000-notch (148213-n))
def tiles:=kept
theorem tile:x∈tiles↔x.degree≤148213∧ord x≤63000 ∧
  x 3≤63000∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,kept,allBox,mem_filter,entry,headroom]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem keys_card(m:ℕ):(keys m).card=bill m:=by
 simp[keys,card_sigma,bill]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound(α:k)(m:ℕ):
  finrank k (targets α m)≤bill m:=by
 rw[targets,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem key_mem(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤148213)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold headroom at htop
  split<;>omega
 let J:=unitJet α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[project_zero]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
   change lineX α^m∣ _ at hh
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤63000→d≤63000 →
   h<Tickets.fee 63000 63000 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤130356∨i=q-(63000-notch (148213-q)):=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       clear * - ha hw hd he this; omega
      have hq:q≤148213:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤148213 by omega,hw,hd,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤148213)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤148213)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤148213) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
    (show 148213-(a+b+c+d)≤148213-(i+b+c+d) by clear * - ha hi'; omega)) 63000)))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem mono_tile(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,htop⟩:=tile.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 rw[deg_eq] at htop
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 seriesSpace k tiles (fun x=>n-d*x.degree)
def heightSum(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance collect_finite:Module.Finite k (collect k d n):=space_finite
theorem collect_physical:collect k d n≤physical k 148213 63000 63000 d n:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 rw[tiles,kept,allBox] at ha
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem collected(α β:k)(m d n:ℕ):
  (collect k d n).map (channel α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (series_mem.mp hF x hx).1 _
theorem estimate[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  heightSum d n≤Fintype.card ι*bill m+finrank k (vault pin msg m 148213 63000 63000 d n):=by
 rw[show heightSum d n=finrank k (collect k d n) from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=vault pin msg m 148213 63000 63000 d n) (fun i=>channel (pin i) (msg i) m)
  (fun G hG he=>mem_vault.mpr
   ⟨collect_physical hG,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift(hx:x∈tiles):charge 110060 x≤newFee x:=by
 have h:=tile.mp hx
 unfold headroom at h
 rw[charge,newFee,old,loss]
 simp only[Tickets.fee,Tickets.saved,Tickets.gain,offset]
 rw[deg_eq] at h ⊢
 split
 · simp
 omega
theorem saving:bill 110060+18698897990438665334≤cost 148213 63000 63000 110060:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>fee_lift hx)) _) ?_
 exact charge_drop
theorem corner_bound[Fintype ι](pin msg:ι→k)(d n:ℕ):
  columns 148213 63000 63000 d n+3*columns 146311 20813 20813 d n +
   3*columns 144293 18851 18851 d n +
   3*columns 142131 16757 16757 d n +
   3*columns 139780 14495 14495 d n +
   3*columns 137166 12003 12003 d n +
   3*columns 134148 9164 9164 d n +
   3*columns 130356 5673 5673 d n +
   Fintype.card ι*18698897990438665334 ≤
  3*columns 148213 20813 20813 d n +
   3*columns 146311 18851 18851 d n +
   3*columns 144293 16757 16757 d n +
   3*columns 142131 14495 14495 d n +
   3*columns 139780 12003 12003 d n +
   3*columns 137166 9164 9164 d n +
   3*columns 134148 5673 5673 d n +
   Fintype.card ι*cost 148213 63000 63000 110060 +
   finrank k (vault pin msg 110060 148213 63000 63000 d n):=by
 have he:=estimate pin msg 110060 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) saving
 rw[Nat.mul_add] at hs
 have hl0:=lost_bound (by decide:63000≤146311) (by decide:146311≤148213)
  (by decide:42186+20813+1=63000) d n
 have hl1:=lost_bound (by decide:63000≤144293) (by decide:144293≤146311)
  (by decide:44148+18851+1=63000) d n
 have hl2:=lost_bound (by decide:63000≤142131) (by decide:142131≤144293)
  (by decide:46242+16757+1=63000) d n
 have hl3:=lost_bound (by decide:63000≤139780) (by decide:139780≤142131)
  (by decide:48504+14495+1=63000) d n
 have hl4:=lost_bound (by decide:63000≤137166) (by decide:137166≤139780)
  (by decide:50996+12003+1=63000) d n
 have hl5:=lost_bound (by decide:63000≤134148) (by decide:134148≤137166)
  (by decide:53835+9164+1=63000) d n
 have hl6:=lost_bound (by decide:63000≤130356) (by decide:130356≤134148)
  (by decide:57326+5673+1=63000) d n
 have hx:(∑x∈allBox \ kept,(n-d*x.degree)) +
   heightSum d n=columns 148213 63000 63000 d n:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset ..
  rw[heightSum,tiles,sum_sdiff hk,columns,allBox]
 have hu:allBox \ kept⊆skipped 148213 63000 146311 42186 ∪
   skipped 146311 63000 144293 44148 ∪
   skipped 144293 63000 142131 46242 ∪
   skipped 142131 63000 139780 48504 ∪
   skipped 139780 63000 137166 50996 ∪
   skipped 137166 63000 134148 53835 ∪
   skipped 134148 63000 130356 57326:=by
  intro x h
  rw[kept,mem_sdiff,mem_filter] at h
  obtain⟨h,h'⟩:=h
  have hn:¬headroom x.degree (x 1+x 2+x 3):=fun g=>h' ⟨h,g⟩
  rw[allBox,entry] at h
  simp only[mem_union,skipped_iff]
  unfold headroom notch at hn
  split_ifs at hn<;>omega
 have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun x=>n-d*x.degree)
  hu (fun _ _ _=>Nat.zero_le _)
 have sum_union_le (A B:Finset Shape) (f:Shape→ℕ):
   ∑x∈A ∪ B,f x≤ ∑x∈A,f x + ∑x∈B,f x:=by
  rw[←Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
  exact Nat.le_add_right ..
 have hm1:=sum_union_le (skipped 148213 63000 146311 42186)
  (skipped 146311 63000 144293 44148) (fun x=>n-d*x.degree)
 have hm2:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148)
  (skipped 144293 63000 142131 46242) (fun x=>n-d*x.degree)
 have hm3:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242)
  (skipped 142131 63000 139780 48504) (fun x=>n-d*x.degree)
 have hm4:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504)
  (skipped 139780 63000 137166 50996) (fun x=>n-d*x.degree)
 have hm5:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996)
  (skipped 137166 63000 134148 53835) (fun x=>n-d*x.degree)
 have hm6:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996 ∪ skipped 137166 63000 134148 53835)
  (skipped 134148 63000 130356 57326) (fun x=>n-d*x.degree)
 clear * - he hs hl0 hl1 hl2 hl3 hl4 hl5 hl6 hx hh hm1 hm2 hm3 hm4 hm5 hm6; omega
end Aster71.Contact.ScalarLongCut
end
end MidBridge
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
open Aster71
noncomputable section
section
open Aster71
namespace Scalar7109.Contact.JointSeed
open Finset
open scoped Classical
def subtotal(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤11 then
  loop (fun c=>loop (fun b=>g b c d) (40-3*d-2*c+1)) ((40-3*d)/2+1) else 0
def capacity:=clipped (rowCols 83 131071 (72*178286)) (extraCol 131071 (72*178286))
def demand:=clipped (baseFee 72) (extraFee 72)
theorem sum0:subtotal capacity 0=175846899885∧subtotal demand 0=594600 :=Kq
theorem sum1:subtotal capacity 1=154020646455∧subtotal demand 1=538321 :=Kq
theorem sum2:subtotal capacity 2=133318078699∧subtotal demand 2=482448 :=Kq
theorem sum3:subtotal capacity 3=113790213915∧subtotal demand 3=426939 :=Kq
theorem sum4:subtotal capacity 4=95492115870∧subtotal demand 4=371888 :=Kq
theorem sum5:subtotal capacity 5=78478848331∧subtotal demand 5=317509 :=Kq
theorem sum6:subtotal capacity 6=62805475065∧subtotal demand 6=264136 :=Kq
theorem sum7:subtotal capacity 7=48527059839∧subtotal demand 7=212223 :=Kq
theorem sum8:subtotal capacity 8=36144015021∧subtotal demand 8=164534 :=Kq
theorem sum9:subtotal capacity 9=25276926304∧subtotal demand 9=119822 :=Kq
theorem sum10:subtotal capacity 10=16437651063∧subtotal demand 10=81288 :=Kq
theorem sum11:subtotal capacity 11=9238330670∧subtotal demand 11=47800 :=Kq
theorem sum12:subtotal capacity 12=0∧subtotal demand 12=0 :=Kq
theorem sum13:subtotal capacity 13=0∧subtotal demand 13=0 :=Kq
def subtotals:List (ℕ×ℕ):=[
 (175846899885,594600),
 (154020646455,538321),
 (133318078699,482448),
 (113790213915,426939),
 (95492115870,371888),
 (78478848331,317509),
 (62805475065,264136),
 (48527059839,212223),
 (36144015021,164534),
 (25276926304,119822),
 (16437651063,81288),
 (9238330670,47800),
 (0,0),
 (0,0)]
def cols(i:ℕ):=(subtotals[i]?.getD (0,0)).1
def fees(i:ℕ):=(subtotals[i]?.getD (0,0)).2
theorem read_sums(i:ℕ)(hi:i<14):
  subtotal capacity i=cols i∧subtotal demand i=fees i:=by
 interval_cases i
 · exact sum0
 · exact sum1
 · exact sum2
 · exact sum3
 · exact sum4
 · exact sum5
 · exact sum6
 · exact sum7
 · exact sum8
 · exact sum9
 · exact sum10
 · exact sum11
 · exact sum12
 · exact sum13
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<14→subtotal g i=data i):
  rows 40 11 g=loop data 14:=by
 unfold rows
 rw[show 40/3+1=14 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)
theorem join{a b c d:ℕ}(ha:a=c)(hb:b=d)(he:c=262144*d+19667965):
  a=262144*b+19667965:=by rw[ha,hb,he]
theorem surplus:
  heightSum 131071 (72*178286)=262144*bill 72+19667965:=by
 have hc:=table capacity cols (fun i hi=>(read_sums i hi).1)
 have hf:=table demand fees (fun i hi=>(read_sums i hi).2)
 have ha:=(col_rows (show 0<131071 by decide) (72*178286)).symm.trans hc
 have hb:=(fee_rows 72).symm.trans hf
 exact join ha hb Kq
theorem small_pick{k ι:Type} [Field k][Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈(vault pin msg 72 97 40 11 131071 (72*178286)⊓collect k 131071 (72*178286)),F≠0:=by
 apply pick_tile
 rewrite [hn,surplus]
 exact Nat.lt_add_of_pos_right (by decide)
end Scalar7109.Contact.JointSeed
end
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
def grid(ρ:K →+* k):=fun i=>ρ (P1.node i)
def word(ρ:K →+* k)(fam:Family):=fun i=>ρ (fam.r i)
def fieldJet(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(z:K):=point E ((fam.g z).map ρ)
theorem grid_inj(ρ:K →+* k):Function.Injective (grid ρ):=
 ρ.injective.comp P1.node.injective
variable[CharP k 2130706433]
theorem sample_order{g:ℕ}(hz:z∈fam.labels)
  (hp:(fam.g z).natDegree≤d)(hg:d+g=178286)
  (hf:altitude d F+g*j< m*178286)(ha:accepts (grid ρ) (word ρ fam) m F):
  toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 obtain⟨s,hs,hc⟩:=fam.choose_hits hz
 refine order_at (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans hp)
  (hc.trans hg.symm) ?_ (by rw[hc];exact hf) ha
 intro i hi
 rw[grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
 rfl
theorem new_seed(ρ:K →+* k)(fam:Family)(hcount:10000000000000000=fam.labels.card)(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071):
  ∃F:Form k,Seed fam (fieldJet E ρ fam) F∧accepts (grid ρ) (word ρ fam) 72 F:=by
 obtain⟨F,hF,hn⟩:=JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hp,ha⟩:=mem_vault.mp hF.1
 obtain⟨hb,hh⟩:=(physical_iff (by decide)).mp hp
 obtain⟨hd,hi⟩:=full_box.mp (box_mono le_rfl le_rfl (by decide:11≤40) hb)
 refine⟨F,⟨hn,hd,hi,hh,(fun z hz=> ?_),hcount⟩,ha⟩
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=47215) hz (hdeg hz) (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
def boundaryRow(k:Type)[Field k](d n:ℕ):Form k →ₗ[k] (Shape→k) where
 toFun R x:=(R.coeff x).coeff (n-d*x.degree)
 map_add' R S:=by
  ext x:1
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
 map_smul' c R:=by
  ext x:1
  rw[inner_smul,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Pi.smul_apply,
   RingHom.id_apply,smul_eq_mul]
theorem physical_height(hp:F∈physical k a w l d (n+1))(x:Shape):
  (F.coeff x).natDegree≤n-d*x.degree:=by
 by_cases hx:x∈F.support
 · have:=(phys_mem.mp hp _ hx).2
   omega
 rw[notMem_support_iff.mp hx,Polynomial.natDegree_zero]
 exact Nat.zero_le _
theorem boundary_fall(hf:F∈vault pin msg m a w l d (n+1))
  (he:boundaryRow k d n F=0):F∈vault pin msg m a w l d n:=by
 obtain⟨hp,ha⟩:=mem_vault.mp hf
 refine mem_vault.mpr ⟨phys_mem.mpr fun x hx=> ?_,ha⟩
 obtain⟨hb,hh⟩:=phys_mem.mp hp _ hx
 refine⟨hb,?_⟩
 by_contra he'
 have h₀:(F.coeff x).coeff (n-d*x.degree)=0:=congrFun he x
 rw[show n-d*x.degree=(F.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
 exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp hx) h₀
theorem boundary_rank(pin msg:ι→k)(m a w l d n:ℕ):
  finrank k (vault pin msg m a w l d (n+1)) ≤
   finrank k ((vault pin msg m a w l d (n+1)).map (boundaryRow k d n)) +
   finrank k (vault pin msg m a w l d n):=
 cut_dim _ fun _ hf he=>boundary_fall hf he
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type} [Fintype ι]{W:ι→Form k}
theorem physical_relation(hf:∀i,W i∈physical k a w l d (n+1))
  (hi:LinearIndependent k (fun i=>boundaryRow k d n (W i)))
  (p:ι→ Polynomial k)(hh: ∑i,cc (p i)*W i=0)(i:ι):p i=0:=by
 by_contra he
 let S:=Finset.univ.filter (fun j=>p j≠0)
 obtain⟨j,hj,hmax⟩:=Finset.exists_max_image S (fun j=>(p j).natDegree)
  ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
 have hj':=(mem_filter.mp hj).2
 have hle (i:ι):(p i).natDegree≤(p j).natDegree:=by
  by_cases h:p i=0
  · rw[h,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
 apply Polynomial.leadingCoeff_ne_zero.mpr hj'
 rw[←Polynomial.coeff_natDegree]
 refine Fintype.linearIndependent_iff.mp hi (fun i=>(p i).coeff (p j).natDegree) ?_ j
 ext x:1
 have hh':=congrArg (fun P:Form k=>
  (P.coeff x).coeff ((p j).natDegree+(n-d*x.degree))) hh
 simp only[MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Polynomial.finsetSum_coeff,
  MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hh'
 rw[Finset.sum_apply]
 refine Eq.trans (sum_congr rfl fun i _=> ?_) hh'
 rw[Polynomial.coeff_mul_add_eq_of_natDegree_le (hle i) (physical_height (hf i) x)]
 rfl
theorem boundary_independent(hf:∀i,W i∈physical k a w l d (n+1))
  (hi:LinearIndependent k (fun i=>boundaryRow k d n (W i))):
  LinearIndependent E (fun i=>toE (W i)):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 obtain⟨q,hq,p,hp⟩:=clear_scalar (E:=k) c
 have hh: ∑j,cc (p j)*W j=0:=by
  apply base_inj (E:=E)
  rw[map_sum,map_zero]
  have he:=congrArg (fun F:MvPolynomial Coord E=>ν q•F) hc
  rw[smul_zero,Finset.smul_sum] at he
  refine Eq.trans (sum_congr rfl fun j _=> ?_) he
  rw[map_mul,map_C,hp,smul_smul,Algebra.smul_def,algebraMap_eq]
 have he:=physical_relation hf hi p hh i
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[he,map_zero]))).resolve_left hq
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type}{pin msg:ι→k}
def strata(E:Type)[Field E][Algebra (Polynomial k) E](pin msg:ι→k)(m a w d n:ℕ):=
 Submodule.span E ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) ''
  (vault pin msg m a w w d n:Set (Form k)))
theorem vault_cap(hF:F∈vault pin msg m a w w d n):
  toE F∈flat.frame E a w:=by
 rw[flat_mem,base_degree,base_index]
 exact full_box.mp (phys_le (mem_vault.mp hF).1)
theorem strata_cap:strata E pin msg m a w d n≤flat.frame E a w:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨F,hF,rfl⟩
 exact vault_cap hF
instance strata_finite:Module.Finite E (strata E pin msg m a w d n):=
 Submodule.finiteDimensional_of_le strata_cap
theorem strata_step(hn:n<t):
  finrank k (vault pin msg m a w w d (n+1)) ≤
   finrank E (strata E pin msg m a w d t)+finrank k (vault pin msg m a w w d n):=by
 refine(boundary_rank ..).trans (Nat.add_le_add_right ?_ _)
 let V:=vault pin msg m a w w d (n+1)
 let W:=V.map (boundaryRow k d n)
 let B:=Module.finBasis k W
 have hm (i:Fin (finrank k W)):
   ∃p∈V,boundaryRow k d n p=(B i).val:=(B i).property
 choose p hp he using hm
 have hi:LinearIndependent k (fun i=>boundaryRow k d n (p i)):=by
  simp_rw [he]
  exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
 have hj:=boundary_independent (E:=E) (fun i=>(mem_vault.mp (hp i)).1) hi
 have hs:Submodule.span E (Set.range fun i=>toE (p i))≤ strata E pin msg m a w d t:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Submodule.subset_span ⟨p i,?_,rfl⟩
  obtain⟨h₁,h₂⟩:=mem_vault.mp (hp i)
  obtain⟨h₃,h₄⟩:=(physical_iff (Nat.succ_pos _)).mp h₁
  exact mem_vault.mpr ⟨(physical_iff ((Nat.zero_le _).trans_lt hn)).mpr
   ⟨h₃,h₄.trans_le hn⟩,h₂⟩
 have h:=Submodule.finrank_mono hs
 rw[finrank_span_eq_card hj,Fintype.card_fin] at h
 exact h
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
def heightAt(m j:ℕ):=m*178286-47215*j
def tier(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 strata E (grid ρ) (word ρ fam) m a w 131071 (heightAt m j)
theorem short_row(hf:F∈physical k 7619 3284 3284 131071 n)
  (hn:n≤5645*178286):ShortEq k (toE F):=by
 refine⟨F,10903,5645*178286+1055*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   clear * - hn ht hd; omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem vault_order(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071)(hf:F∈vault (grid ρ) (word ρ fam) m a w w 131071 (heightAt m j))
  (hz:z∈fam.labels):toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 by_cases hh:0<heightAt m j
 · obtain⟨hp,ha⟩:=mem_vault.mp hf
   have ht:=((physical_iff hh).mp hp).2
   exact sample_order (g:=47215) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem tier_stage(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071)(m a w j:ℕ):
  Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j):=by
 refine⟨strata_cap,?_⟩
 intro R hR z hz
 have hs:tier E ρ fam m a w j≤(thick (fieldJet E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact vault_order hdeg hF hz
 exact hs hR
theorem tier_short(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071)(j:ℕ):
  tier E ρ fam 5645 7619 3284 j ≤
   Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>vault_order hdeg hF hz⟩
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem tally_step{U:ℕ→ℕ}(h:∀i<n,U (i+1)≤ m+U i)(hj:j≤n):
  U n≤U j+(n-j)*m:=by
 induction n,hj using Nat.le_induction with
 | base=>simp
 | succ n hle ih=>
  have hh:=ih (fun i hi=>h i (hi.trans (Nat.lt_succ_self _)))
  rw[Nat.succ_sub hle,Nat.succ_mul]
  exact(h n (Nat.lt_succ_self _)).trans (by omega)
theorem tally(U V:ℕ→ℕ)(n g N:ℕ)(h₀:U 0=0)
  (h:∀j,∀i<n-g*j,U (i+1)≤V j+U i)(hl:V N=0):
  U n≤g * ∑j∈range N,V j:=by
 have hh (a:ℕ):U n≤U (n-g*a)+g * ∑j∈range a,V j:=by
  induction a with
  | zero=>simp
  | succ a ih=>
   have he:=tally_step (h a)
    (show n-g*(a+1)≤n-g*a by rw[Nat.mul_succ];clear * -; omega)
   have hb:n-g*a-(n-g*(a+1))≤g:=by rw[Nat.mul_succ];clear * -; omega
   rw[sum_range_succ,mul_add g _ (V a)]
   have hm:=Nat.mul_le_mul_right (V a) hb
   omega
 have he:=tally_step (h N) (Nat.zero_le _)
 rw[hl,h₀,mul_zero,add_zero] at he
 have:=hh N
 omega
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433]
theorem tier_bill(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071)(m a w:ℕ):
  columns a w w 131071 (m*178286) ≤
   262144*cost a w w m+47215*∑j∈range a,finrank E (tier E ρ fam m a w j):=by
 have h:=vault_bound (grid ρ) (word ρ fam) m a w w 131071 (m*178286)
 rw[IRSProfile.card_index] at h
 refine h.trans (Nat.add_le_add_left ?_ _)
 apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) m a w w 131071 n))
  (fun j=>finrank E (tier E ρ fam m a w j)) (m*178286) 47215 a
 · rw[vault_zero,finrank_bot]
 · exact fun j i hi=>strata_step hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
end
end Scalar7109.Contact
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
open Aster71
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{δ:Derivation ℤ E E}
theorem point_aligned(hd:NaturalDeriv k δ)(P:Polynomial k):
  Aligned δ (point E P) 3:=by
 intro i hi
 unfold point
 rw[hd]
 fin_cases i<;>first | rfl | exact(lt_irrefl _ hi).elim
theorem sample_init(ρ:K →+* k)(fam:Family)(z:K):
  fieldJet E ρ fam z 0 =
   (translate ((lifted E).comp ρ) (ν Polynomial.X) (fam.g z)).coeff 0:=by
 rw[Aster71.translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
 rfl
theorem sample_inj(ρ:K →+* k)(fam:Family):
  Set.InjOn (fun z=>fieldJet E ρ fam z 0) (fam.labels:Set K):=by
 intro x hx y hy he
 exact fam.inj hx hy
  (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))
theorem sample_fresh(ρ:K →+* k)(i:I):
  nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i≠0:=by
 intro he
 exact Polynomial.X_ne_C (ρ (P1.node i))
  (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)
variable[CharP E 2130706433]
theorem sample_char(n:ℕ)(hn:n+1<2130706433):(n+1:E)≠0:=by
 rw[←Nat.cast_add_one]
 exact fun he=>Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
  ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)
theorem sample_base(ρ:K →+* k)(hd:NaturalDeriv k δ):
  PhysicalBase k δ ((lifted E).comp ρ) 2130706433:=
 ⟨⟨ρ,rfl⟩,hd,sample_char,by decide,le_rfl⟩
theorem sample_data(ρ:K →+* k)(hd:NaturalDeriv k δ)(fam:Family):
  JetData fam ((lifted E).comp ρ) (ν Polynomial.X) δ (fieldJet E ρ fam)
   fam.labels 3 2130706433:=
 ⟨fun c=>hd.constant (ρ c),hd.var,sample_char,sample_fresh ρ,Subset.rfl,
  sample_inj ρ fam,fun z _=>sample_init ρ fam z,fun _ _=>point_aligned hd _⟩
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
structure TwoSurpluses:Prop where
 one:262144*cost 7619 3284 3284 5645+40148294330581605109 ≤
  columns 7619 3284 3284 131071 (5645*178286)
 two:3*columns 148213 20813 20813 131071 (110060*178286) +
  3*columns 146311 18851 18851 131071 (110060*178286) +
  3*columns 144293 16757 16757 131071 (110060*178286) +
  3*columns 142131 14495 14495 131071 (110060*178286) +
  3*columns 139780 12003 12003 131071 (110060*178286) +
  3*columns 137166 9164 9164 131071 (110060*178286) +
  3*columns 134148 5673 5673 131071 (110060*178286) +
  262144*cost 148213 63000 63000 110060+109500834198173372932122724 ≤
  columns 148213 63000 63000 131071 (110060*178286)+3*columns 146311 20813 20813 131071 (110060*178286) +
  3*columns 144293 18851 18851 131071 (110060*178286) +
  3*columns 142131 16757 16757 131071 (110060*178286) +
  3*columns 139780 14495 14495 131071 (110060*178286) +
  3*columns 137166 12003 12003 131071 (110060*178286) +
  3*columns 134148 9164 9164 131071 (110060*178286) +
  3*columns 130356 5673 5673 131071 (110060*178286) +
  262144*18698897990438665334
theorem step_scalar{r a b n:ℕ}{s:ℚ}(he:47215*s=(r:ℚ))
  (hh:a+r≤b)(ht:b≤a+47215*n):s≤(n:ℚ):=by
 apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<47215)
 rw[he]
 have hx:r≤47215*n:=Nat.le_of_add_le_add_left (hh.trans ht)
 exact_mod_cast hx
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
def long_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071):
  Supply fam.labels (fieldJet E ρ fam) 148213 63000 148213 (fun _ _=>True) longSum where
 spaces:=tier E ρ fam 110060 148213 63000
 proper:=fun j _=>tier_stage ρ fam hdeg 110060 148213 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=Aster71.Contact.ScalarLongCut.corner_bound (grid ρ) (word ρ fam) 131071 (110060*178286)
  rw[IRSProfile.card_index] at hr
  have ht:finrank k (vault (grid ρ) (word ρ fam) 110060 148213 63000 63000 131071 (110060*178286)) ≤
    47215*∑j∈range 148213,finrank E (tier E ρ fam 110060 148213 63000 j):=by
   apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) 110060 148213 63000 63000 131071 n))
    (fun j=>finrank E (tier E ρ fam 110060 148213 63000 j)) (110060*178286) 47215 148213
   · rw[vault_zero,finrank_bot]
   · exact fun j i hi=>strata_step hi
   obtain⟨z,hz,_⟩:=fam.pair
   rw[(tier_stage ρ fam hdeg 110060 148213 63000 148213).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
  have hx:=h.two
  exact step_scalar (r:=109500834198173372932122724) (a:=0) (b:=finrank k (vault (grid ρ) (word ρ fam) 110060 148213 63000 63000 131071 (110060*178286))) (by unfold longSum;norm_num) (by clear * - hr hx; omega) (by simpa using ht)
def short_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
 spaces:=tier E ρ fam 5645 7619 3284
 proper:=fun j _=>tier_stage ρ fam hdeg 5645 7619 3284 j
 rows:=fun j _=>tier_short ρ fam hdeg j
 lower:=step_scalar (by unfold shortSum;norm_num) h.one (tier_bill ρ fam hdeg 5645 7619 3284)
theorem realized(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071):
  Nonempty (Concrete k fam (fieldJet E ρ fam)):=by
 obtain⟨δ,hd⟩:=natural_exists k E
 obtain⟨B⟩:=fam.basis (fun {_} hz=>(hdeg hz).trans (by decide))
 obtain⟨rate,hr⟩:=Rate.valid B.range
 exact⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
  long_supply h ρ fam hdeg⟩,hdeg,rfl,sample_base ρ hd,short_supply h ρ fam hdeg⟩⟩
end
end Scalar7109.Contact
namespace Scalar7109.Census
open Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def wedge(x:ℤ):ℚ:=
 if 0≤x then (x:ℚ)*(x+1)/2 else 0
theorem line_cut(a b:ℕ):
  (line a b:ℚ)=((b:ℚ)+1)*(a+1-(b:ℚ)/2)+wedge (b-a-1):=by
 by_cases h:b≤a
 · rw[line_eq h,wedge,ite_eq_right (by omega),add_zero]
 have h₀:line a b=line a a:=by
  unfold line
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  rw[mem_range] at hi hn
  omega
 rw[h₀,line_eq le_rfl,wedge,ite_eq_left (by omega)]
 push_cast
 ring
theorem slice_zero(b:ℕ):slice 0 b=1:=by
 unfold slice
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
   intros;omega
 intro i _ hn
 exact sum_eq_zero fun j _=>by omega
theorem raw_zero(b:ℕ):raw 1 3 0 b=1:=by
 unfold raw
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · simpa only[slice,mul_zero,Nat.sub_zero,zero_add] using slice_zero b
 intro i _ hn
 exact sum_eq_zero fun j _=>sum_eq_zero fun k _=>by clear * - hn; omega
def firstCut(x:ℤ):ℤ:=
 if 0≤x then 18*x*(x+2)^2*(x+4)+54*(x%2) else 0
def secondCut(x:ℤ):ℤ:=
 if 0≤x then 9*x*(x-2)*(x+2)^2+27*(x%2)*(1+2*x) else 0
def stair(x:ℤ):ℤ:=if 0≤x then 144*x*(x+1)*(x+2) else 0
theorem stair_diff(x:ℤ):
  (stair x:ℚ)-stair (x-1)=864*wedge x:=by
 rcases lt_trichotomy x 0 with h|rfl|h
 · simp[stair,wedge,h.not_ge,show ¬1≤x by omega]
 · norm_num[stair,wedge]
 simp only[stair,wedge,ite_eq_left h.le,ite_eq_left (show 0≤x-1 by omega)]
 push_cast
 ring
theorem first_diff(x:ℤ):firstCut x-firstCut (x-2)=stair x:=by
 by_cases h:x<0
 · simp[firstCut,stair,h.not_ge,show ¬2≤x by omega]
 by_cases h':x<2
 · interval_cases x<;>decide
 simp only[firstCut,stair,ite_eq_left (show 0≤x by omega),ite_eq_left (show 0≤x-2 by omega),
  show(x-2)%2=x%2 by omega]
 ring
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def rail(x:ℤ):=secondCut x-secondCut (x-1)
theorem start_slice(b:ℕ):
  1=tri 0 b (b%2:ℕ)+((stair (b-1):ℚ)-rail (b-2))/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[tri,stair,rail,secondCut]
 have he:((b:ℤ)-2)%2= ↑(b%2:ℕ):=by omega
 have he':((b:ℤ)-2-1)%2=1-↑(b%2:ℕ):=by omega
 simp only[tri,stair,rail,secondCut,ite_eq_left (show 0≤(b:ℤ)-1 by omega),
  ite_eq_left (show 0≤(b:ℤ)-2 by omega),ite_eq_left (show 0≤(b:ℤ)-2-1 by omega),he,he']
 generalize hq:b%2=r
 push_cast
 ring
theorem slice_cut(a b:ℕ):
  (slice a b:ℚ)=tri a b (b%2:ℕ) +
   ((stair (b-a-1):ℚ)-rail (b-2*(a+1)))/864:=by
 induction a generalizing b with
 | zero=>
  rw[slice_zero,Nat.cast_one,Nat.cast_zero]
  simpa only[Nat.cast_zero,sub_zero,zero_add,mul_one] using start_slice b
 | succ a ih=>
  by_cases hb:b<2
  · rw[slice_eq (by omega),stair,ite_eq_right (by omega),rail,secondCut,
     ite_eq_right (by omega),secondCut,ite_eq_right (by omega)]
    norm_num
  obtain⟨b,rfl⟩:∃t,b=t+2:=⟨b-2,by omega⟩
  rw[slice_step,Nat.cast_add,line_cut,ih,Nat.add_mod_right]
  rw[show((b+2:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a by omega,
   show((b+2:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*(a+1) by omega]
  unfold tri
  push_cast
  linear_combination -(1/864)*stair_diff ((b:ℤ)-a)
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def coefD:ℕ→ℤ
 | 0=>0 | 1=> -22 | 2=>64 | 3=> -54 | 4=>32 | _=>10
def thirdCut(x:ℤ):ℤ:=
 if 0≤x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+coefD (x%6).toNat else 0
def extra(a b:ℤ):=
 firstCut (b-(a+1))-secondCut (b-2*(a+1))+thirdCut (b-3*(a+1))
theorem start_raw(b:ℕ):
  1=Aster71.Census.portion 0 b (b%6)+(extra 0 b:ℚ)/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[Aster71.Census.portion,quartic,coefA,coefB,coefC,
    extra,firstCut,secondCut,thirdCut,coefD]
 have he:((b:ℤ)-1)%2= ↑((b%6+1)%2:ℕ):=by omega
 have hf:((b:ℤ)-2)%2= ↑((b%6)%2:ℕ):=by omega
 have hg:((b:ℤ)-3)%3= ↑((b%6)%3:ℕ):=by omega
 have hh:(((b:ℤ)-3)%6).toNat=(b%6+3)%6:=by omega
 simp only[extra,zero_add,mul_one,firstCut,secondCut,thirdCut,
  ite_eq_left (show 0≤(b:ℤ)-1 by omega),ite_eq_left (show 0≤(b:ℤ)-2 by omega),
  ite_eq_left (show 0≤(b:ℤ)-3 by omega),he,hf,hg,hh]
 have hb:b%6<6:=by omega
 generalize b%6=r at hb ⊢
 interval_cases r<;>norm_num[Aster71.Census.portion,quartic,coefA,coefB,coefC,coefD]<;>ring
theorem extra_diff(a b:ℤ):
  extra (a+1) (b+3)-extra a b=stair (b-a+1)-rail (b-2*a-1):=by
 unfold extra rail
 rw[←first_diff,show b+3-(a+1+1)=b-a+1 by ring,
  show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
  show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
 ring
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem raw_cut(a b:ℕ):
  (raw 1 3 a b:ℚ)=Aster71.Census.portion a b (b%6)+(extra a b:ℚ)/864:=by
 induction a generalizing b with
 | zero=>
  rw[raw_zero,Nat.cast_one,Nat.cast_zero,Nat.cast_zero]
  exact start_raw b
 | succ a ih=>
  by_cases hb:b≤a+1
  · rw[raw_eq hb,extra,firstCut,ite_eq_right (by omega),secondCut,
     ite_eq_right (by omega),thirdCut,ite_eq_right (by omega)]
    norm_num
  by_cases hb':b<3
  · obtain rfl:a=0:=by omega
    obtain rfl:b=2:=by omega
    rw[show raw 1 3 (0+1) 2=4 by decide]
    norm_num[Aster71.Census.portion,quartic,coefA,coefB,coefC,extra,firstCut,secondCut,thirdCut]
  obtain⟨b,rfl⟩:∃t,b=t+3:=⟨b-3,by omega⟩
  rw[raw_step (by decide),Nat.cast_add,slice_cut,ih,show(b+3)%6=(b%6+3)%6 by omega,
   show(b+3)%2=(b%6+3)%2 by omega]
  rw[show((b+3:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a+1 by omega,
   show((b+3:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*a-1 by omega]
  have he:=congrArg (Int.cast (R:=ℚ)) (extra_diff (a:ℤ) b)
  simp only[Int.cast_sub] at he
  simp only[Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw[portion_step _ _ _ (by omega)]
  linarith only[he]
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def Fourth(n:ℕ)(f:ℕ→ℤ):=
 ∀i:ℕ,i+5<n→f (i+5)+10*f (i+3)+5*f (i+1) =
   f i+5*f (i+4)+10*f (i+2)
def interp(a b c d e p q r s t:ℤ):ℤ:=
 a*p+b*(q-p)+c*(r-2*q+p)+d*(s-3*r+3*q-p)+e*(t-4*s+6*r-4*q+p)
def mid(n:ℕ)(f:ℕ→ℤ):=
 interp n (n.choose 2) (n.choose 3) (n.choose 4) (n.choose 5) (f 0) (f 1) (f 2) (f 3) (f 4)
theorem mid_succ{f:ℕ→ℤ}(h:Fourth (n+1) f):
  mid (n+1) f=mid n (fun i=>f (i+1))+f 0:=by
 have he:(n.choose 5:ℤ)*(f 5+10*f 3+5*f 1-(f 0+5*f 4+10*f 2))=0:=by
  by_cases hn:5≤n
  · rw[h 0 (by omega),sub_self,mul_zero]
  rw[Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
 unfold mid interp
 simp only[show ∀i,(n+1).choose (i+1)=n.choose i+n.choose (i+1) from
  fun i=>Nat.choose_succ_succ' n i,Nat.choose_one_right]
 push_cast
 linear_combination -he
theorem mid_eq{f:ℕ→ℤ}(h:Fourth n f):
  mid n f= ∑i∈range n,f i:=by
 induction n generalizing f with
 | zero=>simp[mid,interp]
 | succ n ih=>
  rw[mid_succ h,sum_range_succ',ih]
  intro i hi
  simpa only[Nat.add_right_comm _ 1] using h (i+1) (by omega)
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
abbrev PairN:=ℕ×ℕ
def amt(x:PairN):ℤ:=(x.1:ℤ)-x.2
def flipN(x:PairN):PairN:=(x.2,x.1)
def plusN(x y:PairN):PairN:=(x.1+y.1,x.2+y.2)
def timesN(x y:PairN):PairN:=(x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def totalN(f:ℕ→ PairN):ℕ→ PairN
 | 0=>(0,0)
 | n+1=>plusN (totalN f n) (f n)
theorem amt_flip(x:PairN):amt (flipN x)= -amt x:=by
 unfold amt flipN;dsimp only;ring
theorem amt_plus(x y:PairN):amt (plusN x y)=amt x+amt y:=by
 unfold amt plusN;dsimp only;push_cast;ring
theorem amt_times(x y:PairN):amt (timesN x y)=amt x*amt y:=by
 unfold amt timesN;dsimp only;push_cast;ring
theorem amt_total(f:ℕ→ PairN)(n:ℕ):
  amt (totalN f n)= ∑i∈range n,amt (f i):=by
 induction n with
 | zero=>simp[totalN,amt]
 | succ n ih=>rw[totalN,amt_plus,ih,sum_range_succ]
def bin(n k:ℕ):=n.descFactorial k/k.factorial
def series(n:ℕ)(f:ℕ→ PairN):PairN:=
 if n=0 then (0,0) else
 let b:=bin n 2
 let c:=bin n 3
 let d:=bin n 4
 let e:=bin n 5
 plusN (timesN (n+c+e,b+d) (f 0))
  (plusN (timesN (b+3*d,2*c+4*e) (f 1))
   (plusN (timesN (c+6*e,3*d) (f 2))
    (plusN (timesN (d,4*e) (f 3)) (timesN (e,0) (f 4)))))
theorem amt_series{f:ℕ→ PairN}(h:Fourth n (fun i=>amt (f i))):
  amt (series n f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[series,amt]
 rw[series,ite_eq_right hn,←mid_eq h]
 simp only[amt_plus,amt_times,bin,←Nat.choose_eq_descFactorial_div_factorial,mid,interp]
 unfold amt
 push_cast
 ring
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def lane(n m r:ℕ):=(n+m-1-r)/m
theorem lane_lt(hm:0< m):j<lane n m r↔r+m*j<n:=by
 change j+1≤(n+m-1-r)/m↔_
 rw[Nat.le_div_iff_mul_le hm,Nat.add_mul,one_mul,mul_comm j m]
 omega
theorem by_lane{M:Type} [AddCommMonoid M](hm:0< m)(f:ℕ→M)(n:ℕ):
  ∑r∈range m,∑j∈range (lane n m r),f (r+m*j)= ∑i∈range n,f i:=by
 rw[sum_sigma']
 refine sum_bij' (fun x _=>x.1+m*x.2) (fun i _=>⟨i%m,i/m⟩) ?_ ?_ ?_ ?_ ?_
 · intro x hx
   exact mem_range.mpr ((lane_lt hm).mp (mem_range.mp (mem_sigma.mp hx).2))
 · intro i hi
   exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),mem_range.mpr
    ((lane_lt hm).mpr (by rw[Nat.mod_add_div];exact mem_range.mp hi))⟩
 · rintro ⟨r,j⟩ hx
   have hr:r< m:=mem_range.mp (mem_sigma.mp hx).1
   dsimp only
   rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt hr,zero_add]
 · exact fun i _=>Nat.mod_add_div i m
 exact fun _ _=>rfl
def grouped(n m:ℕ)(f:ℕ→ PairN):=
 if n=0 then (0,0) else
  totalN (fun r=>series (lane n m r) (fun i=>f (r+m*i))) m
theorem amt_grouped{f:ℕ→ PairN}(hm:0< m)
  (h:∀r:ℕ,r< m→Fourth (lane n m r) (fun i=>amt (f (r+m*i)))):
  amt (grouped n m f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[grouped,amt]
 rw[grouped,ite_eq_right hn,amt_total,←by_lane hm (fun i=>amt (f i)) n]
 exact sum_congr rfl fun r hr=>amt_series (h r (mem_range.mp hr))
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def coefPlus:ℕ→ℕ
 | 0=>54 | 1=>32 | 2=>118 | 3=>0 | 4=>86 | _=>64
theorem plus_eq(r:ℕ):(coefPlus r:ℤ)-54=coefD r:=by
 by_cases hr:r<5
 · interval_cases r<;>decide
 obtain⟨r,rfl⟩:∃i,r=i+5:=⟨r-5,by omega⟩
 rfl
def adjOne(x:ℕ):PairN:=
 (18*x*(x+2)^2*(x+4)+54*(x%2),0)
def adjTwo(x:ℕ):PairN:=
 (9*x^2*(x+2)^2+27*(x%2)*(1+2*x),18*x*(x+2)^2)
def adjThree(x:ℕ):PairN:=
 (2*x^4+72*x+coefPlus (x%6),8*x^3+12*x^2+32*(x%3)*x+54)
theorem amt_one(x:ℕ):
  amt (adjOne x)=18*(x:ℤ)*(x+2)^2*(x+4)+54*(x%2:ℕ):=by
 simp only[adjOne,amt];push_cast;ring
theorem amt_two(x:ℕ):
  amt (adjTwo x)=9*(x:ℤ)*(x-2)*(x+2)^2+27*(x%2:ℕ)*(1+2*x):=by
 simp only[adjTwo,amt];push_cast;ring
theorem amt_three(x:ℕ):
  amt (adjThree x)=2*(x:ℤ)^4-8*x^3-12*x^2+(72-32*(x%3:ℕ))*x+coefD (x%6):=by
 simp only[adjThree,amt,←plus_eq];push_cast;ring
def adjust(f:ℕ→ PairN)(x y:ℕ):PairN:=
 if y≤x then f (x-y) else (0,0)
theorem adjust_eq{F:ℤ→ℤ}{f:ℕ→ PairN}(ht:∀x:ℕ,amt (f x)=F x)
  (hn:∀x:ℤ,x<0→F x=0)(x y:ℕ):
  amt (adjust f x y)=F ((x:ℤ)-y):=by
 unfold adjust
 split
 · rw[ht,Nat.cast_sub (by assumption)]
 rw[hn _ (by omega)]
 rfl
theorem adj_one:∀x:ℕ,amt (adjOne x)=firstCut x:=by
 intro x
 rw[amt_one,firstCut,ite_eq_left (by omega)]
 push_cast
 rfl
theorem adj_two:∀x:ℕ,amt (adjTwo x)=secondCut x:=by
 intro x
 rw[amt_two,secondCut,ite_eq_left (by omega)]
 push_cast
 rfl
theorem adj_three:∀x:ℕ,amt (adjThree x)=thirdCut x:=by
 intro x
 rw[amt_three,thirdCut,ite_eq_left (by omega)]
 push_cast
 rw[show((x:ℤ)%6).toNat=x%6 by omega]
end
end Scalar7109.Census
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71
noncomputable section
namespace Scalar7109.Census
open Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def gradeA:ℕ→ℕ
 | 0=>864 | 1=>660 | 2=>672 | 3=>756 | 4=>768 | _=>564
def gradeB:ℕ→ℕ
 | 0=>360 | 1=>446 | 2=>424 | 3=>414 | 4=>392 | _=>478
def gradeC:ℕ→ℕ
 | 0=>864 | 1=>655 | 2=>608 | 3=>783 | 4=>736 | _=>527
def sourceN(a b:ℕ):PairN:=
 let r:=b%6
 (a*(24*b^3+252*b^2+792*b+gradeA r)+b*gradeB r+gradeC r,11*b^4+94*b^3+132*b^2)
def rubric(a b:ℕ):PairN:=
 plusN (plusN (sourceN a b) (adjust adjOne b (a+1)))
  (plusN (flipN (adjust adjTwo b (2*(a+1)))) (adjust adjThree b (3*(a+1))))
theorem amt_source(a b:ℕ):
  amt (sourceN a b) =
   a*(24*(b:ℤ)^3+252*b^2+792*b+gradeA (b%6))+b*gradeB (b%6)+gradeC (b%6)
   -(11*b^4+94*b^3+132*b^2):=by
 simp only[amt,sourceN]
 push_cast
 ring
theorem grade_eq(hr:r<6):
  (gradeA r:ℚ)=coefA r∧(gradeB r:ℚ)=coefB r∧(gradeC r:ℚ)=coefC r:=by
 interval_cases r<;>norm_num[gradeA,gradeB,gradeC,coefA,coefB,coefC]
theorem source_eq(a b:ℕ):
  (amt (sourceN a b):ℚ)=864*Aster71.Census.portion a b (b%6):=by
 obtain⟨ha,hb,hc⟩:=grade_eq (show b%6<6 by omega)
 rw[amt_source]
 unfold Aster71.Census.portion quartic
 push_cast
 rw[ha,hb,hc]
 ring
theorem amt_rubric(a b:ℕ):amt (rubric a b)=864*raw 1 3 a b:=by
 simp only[rubric,amt_plus,amt_flip,
  adjust_eq adj_one (fun x hx=>by rw[firstCut,ite_eq_right hx.not_ge]),
  adjust_eq adj_two (fun x hx=>by rw[secondCut,ite_eq_right hx.not_ge]),
  adjust_eq adj_three (fun x hx=>by rw[thirdCut,ite_eq_right hx.not_ge])]
 apply Int.cast_injective (α:=ℚ)
 push_cast
 rw[source_eq,raw_cut,extra]
 push_cast
 ring
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem Fourth.transfer{f g:ℕ→ℤ}(h:Fourth n g)
  (he:∀i:ℕ,i<n→f i=g i):Fourth n f:=by
 intro i hi
 rw[he _ hi,he (i+3) (by omega),he (i+1) (by omega),he i (by omega),
  he (i+4) (by omega),he (i+2) (by omega)]
 exact h i hi
theorem lane_mod{x:ℕ}{z t:ℤ}(hx:(x:ℤ)=z+m*t):
  x%m=(z%m).toNat:=by
 rw[←Int.toNat_natCast (x%m)]
 simp only[Int.natCast_emod,hx,Int.add_mul_emod_self_left]
def Regular(m:ℕ)(f:ℕ→ PairN):=
 ∀{n:ℕ} {x:ℕ→ℕ} (z t:ℤ),
  (∀i:ℕ,i<n→(x i:ℤ)=z+m*(i*t))→Fourth n (fun i=>amt (f (x i)))
theorem reg_one:Regular 2 adjOne:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  18*y*(y+2)^2*(y+4)+54*r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_one,lane_mod (m:=2) (hx i hi),hx i hi]
 rfl
theorem reg_two:Regular 2 adjTwo:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  9*y*(y-2)*(y+2)^2+27*r*(1+2*y))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_two,lane_mod (m:=2) (hx i hi),hx i hi]
 rfl
theorem reg_three:Regular 6 adjThree:=by
 intro n x z t hx
 let r:=(z%6).toNat
 let s:=(z%3).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+6*(i*t)
  2*y^4-8*y^3-12*y^2+(72-32*s)*y+coefD r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 have he:(x i:ℤ)=z+(↑(3:ℕ):ℤ)*(2*(i*t)):=by rw[hx i hi];push_cast;ring
 rw[amt_three,lane_mod (m:=6) (hx i hi),lane_mod (m:=3) he,hx i hi]
 rfl
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem reg_source{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+(↑(6:ℕ):ℤ)*(i*t)):
  Fourth n (fun i=>amt (sourceN (x i) (y i))):=by
 let r:=(z%6).toNat
 apply Fourth.transfer (g:=fun i=>
  let w:ℤ:=z+6*(i*t)
  (a+i*b)*(24*w^3+252*w^2+792*w+gradeA r)+w*gradeB r+gradeC r
   -(11*w^4+94*w^3+132*w^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_source,lane_mod (m:=6) (hy i hi)]
 push_cast
 rw[hx i hi,hy i hi]
 rfl
theorem grouped_source{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+i*t):
  amt (grouped n 6 (fun i=>sourceN (x i) (y i))) =
   ∑i∈range n,amt (sourceN (x i) (y i)):=by
 apply amt_grouped Dp
 intro r _
 apply reg_source (a+r*b) (6*b) (z+r*t) t
 · intro i hi
   rw[hx _ ((lane_lt Dp).mp hi)];push_cast;ring
 intro i hi
 rw[hy _ ((lane_lt Dp).mp hi)];push_cast;ring
theorem Regular.group{f:ℕ→ PairN}{x:ℕ→ℕ}(h:Regular m f)(hm:0< m)
  (z t:ℤ)(hx:∀i:ℕ,i<n→(x i:ℤ)=z+i*t):
  amt (grouped n m (fun i=>f (x i)))= ∑i∈range n,amt (f (x i)):=by
 apply amt_grouped hm
 intro r _
 apply h (z+r*t) t
 intro i hi
 rw[hx _ ((lane_lt hm).mp hi)];push_cast;ring
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def enter(a b p q:ℕ):=
 if q<p then (b-a+(p-q)-1)/(p-q) else 0
def leave(a b p q n:ℕ):=
 if p<q then min n ((a+(q-p)-b)/(q-p))
  else if p=q∧a<b then 0 else n
theorem clip(a b p q i n:ℕ):
  enter a b p q≤ i∧i<leave a b p q n↔i<n∧b+i*q≤a+i*p:=by
 unfold enter leave
 rcases lt_trichotomy p q with h|rfl|h
 · rw[ite_eq_right h.not_gt,ite_eq_left h,lt_min_iff,Nat.lt_iff_add_one_le,
    Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<q-p by omega),
    Nat.add_mul,one_mul,Nat.mul_sub]
   have he:=Nat.mul_le_mul_left i h.le
   clear * - h he; omega
 · split_ifs<;>omega
 rw[ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right (by omega),
  ←not_lt,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<p-q by omega),
  Nat.add_mul,one_mul,Nat.mul_sub]
 have he:=Nat.mul_le_mul_left i h.le
 clear * - h he; omega
theorem sum_interval{M:Type} [AddCommMonoid M]{lo hi:ℕ}{g:ℕ→M}
  (hc:∀i:ℕ,lo≤ i→i<hi→i<n)
  (hz:∀i:ℕ,i<n→ ¬(lo≤ i∧i<hi)→ g i=0):
  ∑i∈range (hi-lo),g (lo+i)= ∑j∈range n,g j:=by
 let s:=(range n).filter (fun j=>lo≤j∧j<hi)
 have he: ∑i∈range (hi-lo),g (lo+i)= ∑j∈s,g j:=by
  refine sum_bij' (fun x _=>lo+x) (fun y _=>y-lo) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
  · intro x hx
    rw[mem_range] at hx
    exact mem_filter.mpr ⟨mem_range.mpr (hc _ (by omega) (by omega)),by omega⟩
  · intro y hy
    have:=(mem_filter.mp hy).2
    rw[mem_range];omega
  · intros;omega
  intro y hy
  have:=(mem_filter.mp hy).2
  omega
 rw[he]
 refine sum_subset (filter_subset _ _) fun i hi hn=>hz i (mem_range.mp hi) ?_
 exact fun h=>hn (mem_filter.mpr ⟨hi,h⟩)
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def clipped(f:ℕ→ PairN)(m a b p q n:ℕ):PairN:=
 let lo:=enter a b p q
 let hi:=leave a b p q n
 grouped (hi-lo) m (fun i=>f (a+(lo+i)*p-(b+(lo+i)*q)))
theorem amt_clipped{f:ℕ→ PairN}(hf:Regular m f)(hm:0< m)
  {x y:ℕ→ℕ}(hxy:∀i:ℕ,i<n→x i+(b+i*q)=y i+(a+i*p)):
  amt (clipped f m a b p q n)= ∑i∈range n,amt (adjust f (x i) (y i)):=by
 let lo:=enter a b p q
 let hi:=leave a b p q n
 have hc:∀i:ℕ,lo≤ i→i<hi→i<n∧b+i*q≤a+i*p:=
  fun i h₁ h₂=>(clip a b p q i n).mp ⟨h₁,h₂⟩
 have hz:∀i:ℕ,i<n→ ¬(lo≤ i∧i<hi)→amt (adjust f (x i) (y i))=0:=by
  intro i hn hi
  rw[clip] at hi
  have:=hxy i hn
  rw[adjust,ite_eq_right (by omega)]
  rfl
 rw[←sum_interval (hi:=hi) (lo:=lo) (fun i h₁ h₂=>(hc i h₁ h₂).1) hz]
 unfold clipped
 dsimp only
 rw[hf.group hm (a+(lo:ℤ)*p-(b+(lo:ℤ)*q)) ((p:ℤ)-q)]
 · refine sum_congr rfl fun i hi'=> ?_
   rw[mem_range] at hi'
   obtain⟨hn,he⟩:=hc (lo+i) (by omega) (by omega)
   have hh:=hxy (lo+i) hn
   rw[adjust,ite_eq_left (by omega),show x (lo+i)-y (lo+i)=a+(lo+i)*p-(b+(lo+i)*q) by clear * - he hh; omega]
 intro i hi'
 obtain⟨_,he⟩:=hc (lo+i) (by omega) (by omega)
 rw[Nat.cast_sub he]
 push_cast
 ring
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def running(a w b u n:ℕ):PairN:=
 plusN (plusN (grouped n 6 (fun i=>sourceN (a-i*b) (w-i*u)))
  (clipped adjOne 2 w (a+1) b u n))
  (plusN (flipN (clipped adjTwo 2 w (2*(a+1)) (2*b) u n))
   (clipped adjThree 6 w (3*(a+1)) (3*b) u n))
theorem amt_running(ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w):
  amt (running a w b u n)= ∑i∈range n,amt (rubric (a-i*b) (w-i*u)):=by
 have hs:=grouped_source (x:=fun i=>a-i*b) (y:=fun i=>w-i*u) (n:=n)
  a (-(b:ℤ)) w (-(u:ℤ))
  (fun i hi=>by rw[Nat.cast_sub (ha i hi)];push_cast;ring)
  (fun i hi=>by rw[Nat.cast_sub (hw i hi)];push_cast;ring)
 have hx:∀i:ℕ,i<n→w-i*u+(a+1+i*u)=(a-i*b+1)+(w+i*b):=by
  intro i hi
  have:=ha i hi
  have:=hw i hi
  omega
 have h₁:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>a-i*b+1)
  (a:=w) (b:=a+1) (p:=b) (q:=u) reg_one Dp hx
 have hh (t:ℕ):∀i:ℕ,i<n→w-i*u+(t*(a+1)+i*u)=t*(a-i*b+1)+(w+i*(t*b)):=by
  intro i hi
  have he:=Nat.sub_add_cancel (hw i hi)
  have hf:=congrArg (fun v=>t*v) (Nat.sub_add_cancel (ha i hi))
  linarith only[he,hf]
 have h₂:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>2*(a-i*b+1))
  (a:=w) (b:=2*(a+1)) (p:=2*b) (q:=u) reg_two Dp (hh 2)
 have h₃:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>3*(a-i*b+1))
  (a:=w) (b:=3*(a+1)) (p:=3*b) (q:=u) reg_three Dp (hh 3)
 simp only[running,rubric,amt_plus,amt_flip,hs,h₁,h₂,h₃,sum_add_distrib,sum_neg_distrib]
end
end Scalar7109.Census
section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
def debitI(a w c d:ℕ):PairN:=
 if c≤a∧d≤w then rubric (a-c) (w-d) else (0,0)
theorem debitI_eq(a w c d:ℕ):amt (debitI a w c d)=864*debit a w c d:=by
 unfold debitI debit
 split
 · rw[amt_rubric,count_raw (standardS flat_standard) (standardT flat_standard) Dp]
 simp[amt]
def tailI(a w b u n:ℕ):=
 running (a-b) (w-u) b u (min n (min (a/b) (w/u)))
theorem tailI_eq(hb:0<b)(hu:0<u)(a w n:ℕ):
  amt (tailI a w b u n) =
   864*∑i∈range n,(debit a w ((i+1)*b) ((i+1)*u):ℤ):=by
 let m:=min n (min (a/b) (w/u))
 have hc (i:ℕ):i< m↔i<n∧(i+1)*b≤a∧(i+1)*u≤w:=by
  unfold m
  rw[lt_min_iff,lt_min_iff,←Nat.le_div_iff_mul_le hb,←Nat.le_div_iff_mul_le hu]
  rfl
 have ha (i:ℕ) (hi:i<m):i*b≤a-b:=by
  have:=((hc i).mp hi).2.1
  rw[Nat.add_mul,one_mul] at this
  omega
 have hw (i:ℕ) (hi:i<m):i*u≤w-u:=by
  have:=((hc i).mp hi).2.2
  rw[Nat.add_mul,one_mul] at this
  omega
 change amt (running (a-b) (w-u) b u m)=_
 rw[amt_running ha hw,mul_sum]
 refine Eq.trans ?_ (sum_subset (range_mono (show m≤n from min_le_left ..)) ?_)
 · refine sum_congr rfl fun i hi=> ?_
   obtain⟨_,hg⟩:=(hc i).mp (mem_range.mp hi)
   rw[←debitI_eq,debitI,ite_eq_left hg,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
   rw[show a-(i*b+b)=a-b-i*b by omega,show w-(i*u+u)=w-u-i*u by clear * -; omega]
 intro i hi hn
 rw[mem_range] at hi hn
 rw[hc] at hn
 rw[debit,ite_eq_right (by tauto)]
 simp
end Scalar7109.Tests
end
end
open Aster71
noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
section
def floorN(a w b u r t z:ℕ):PairN:=
 plusN (totalN (fun i=>debitI a w ((i+1)*b) ((i+1)*u)) z)
  (tailI (a-z*b) (w-z*u) (b+r) (u+t) (a-z))
def occI(a w b u r t z:ℕ):=
 let x:=floorN a w b u r t z
 (x.1-x.2)/864
theorem roomAt_tail(ha:z*b≤a)(hw:z*u≤w)(r t i:ℕ):
  roomAt a w b u r t z (z+i+1) =
   debit (a-z*b) (w-z*u) ((i+1)*(b+r)) ((i+1)*(u+t)):=by
 rw[roomAt,show z+i+1-z=i+1 by clear * -; omega,
  show(i+1)*r+(z+i+1)*b=z*b+(i+1)*(b+r) by ring,
  show(i+1)*t+(z+i+1)*u=z*u+(i+1)*(u+t) by ring]
 unfold debit
 simp only[show z*b+(i+1)*(b+r)≤a↔(i+1)*(b+r)≤a-z*b by omega,
  show z*u+(i+1)*(u+t)≤w↔(i+1)*(u+t)≤w-z*u by omega,
  Nat.sub_add_eq]
theorem floorN_eq(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  amt (floorN a w b u r t z)=864*occupancy a w b u r t z a:=by
 have hz:=(Nat.le_mul_of_pos_right z hb).trans ha
 have he:∀f:ℕ→ℕ,∑i∈range a,f i=(∑i∈range z,f i)+
   ∑j∈range (a-z),f (z+j):=fun f=>by
  rw[←sum_range_add,Nat.add_sub_of_le hz]
 rw[floorN,amt_plus,amt_total,tailI_eq (by omega) (by omega),occupancy,he]
 simp only[Nat.cast_add,Nat.cast_sum,mul_add,roomAt_tail ha hw]
 congr 1
 rw[mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[debitI_eq,roomAt,Nat.sub_eq_zero_of_le (show i+1≤z from hi)]
 simp
theorem occI_eq(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  occI a w b u r t z= occupancy a w b u r t z a:=by
 have he:=floorN_eq hb hu ha hw r t
 unfold amt at he
 unfold occI
 dsimp only
 clear * - he; omega
end
section
variable{k:ℕ}
def powerI(z k n m:ℕ):=
 let x:=series (min n (z/k+1)) (fun i=>((z-i*k)^m,0))
 x.1-x.2
theorem powerI_eq(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  powerI z k n m= ∑i∈range n,(z-i*k)^m:=by
 let l:=min n (z/k+1)
 let f:ℕ→ PairN:=fun i=>((z-i*k)^m,0)
 have hi (i:ℕ):i<l↔i<n∧i*k≤z:=by
  unfold l
  rw[lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk]
 have hf:Fourth l (fun i=>amt (f i)):=by
  apply Fourth.transfer (g:=fun i=>((z:ℤ)-i*k)^m)
  · intro i _
    rcases hm with rfl|rfl<;>push_cast<;>ring
  intro i hj
  simp only[amt,f,Nat.cast_zero,sub_zero,Nat.cast_pow,Nat.cast_sub ((hi i).mp hj).2,
   Nat.cast_mul]
 have he:=amt_series hf
 simp only[amt,f,Nat.cast_zero,sub_zero,←Nat.cast_sum] at he
 change (series l f).1-(series l f).2=_
 refine Eq.trans (show(series l f).1-(series l f).2= ∑i∈range l,(z-i*k)^m by
  unfold f at *
  omega) ?_
 refine sum_subset (range_mono (min_le_left ..)) fun i hin hn=> ?_
 rw[mem_range] at hin hn
 rw[hi] at hn
 rw[Nat.sub_eq_zero_of_le (by omega),zero_pow (by omega)]
theorem powerI_score(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  (powerI z k n m:ℚ)=powers z k n m:=by
 rw[powerI_eq hk hm,powers,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow]
 by_cases h:i*k≤z
 · rw[Nat.cast_sub h,Nat.cast_mul,max_eq_right]
   exact sub_nonneg.mpr (by exact_mod_cast h)
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
 exact sub_nonpos.mpr (by exact_mod_cast (show z≤ i*k by omega))
end
section
variable{f q k:ℕ}
theorem cast_pospart(a b:ℕ):
  ((a-b:ℕ):ℚ)=max 0 ((a:ℚ)-b):=by
 by_cases he:b≤a
 · rw[Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
  max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a≤b by omega)))]
theorem powerI_scale(hk:0<k)(hf:0<f)(z q n:ℕ):
  (powerI (z*f-q) (k*f) n 4:ℚ) =
   powers (z-(q:ℚ)/f) k n 4*(f:ℚ)^4:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[powerI_eq (Nat.mul_pos hk hf) (Or.inr rfl),powers,sum_mul,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow,←Nat.sub_add_eq,cast_pospart,←mul_pow,max_mul_of_nonneg _ _ hf'.le,
  zero_mul]
 push_cast
 rw[sub_mul,sub_mul,div_mul_cancel₀ _ hf'.ne']
 congr 2
 ring
def normI(h:ℕ):=24*720*h^2
theorem gross_score(hk:0<k)(h z n:ℕ):
  gross h z k n=(powerI z k n 4:ℚ)/normI h:=by
 rw[gross,←powerI_score hk (Or.inr rfl),normI]
 norm_num
theorem gross_shift(hk:0<k)(hf:0<f)(h z q n:ℕ):
  gross h (z-(q:ℚ)/(2*f)) k n =
   (powerI (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(normI h*(2*f:ℚ)^4):=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[gross,powerI_scale hk (show 0<2*f by omega),normI]
 push_cast
 rw[mul_div_mul_right _ _ (by positivity:(2*(f:ℚ))^4≠0)]
 norm_num
end
section
variable{f q k h:ℕ}
def Step(n:ℕ)(x:ℚ):=(n:ℚ)≤x∧x≤(n:ℚ)+1
theorem band_div(a:ℕ)(hb:0<b):Step (a/b) ((a:ℚ)/b):=by
 have hb':(0:ℚ)<b:=by exact_mod_cast hb
 constructor
 · rw[le_div_iff₀ hb']
   exact_mod_cast Nat.div_mul_le_self a b
 rw[div_le_iff₀ hb']
 have h₁:a<(a/b+1)*b:=by
  by_contra! hn
  have:=(Nat.le_div_iff_mul_le hb).mpr hn
  omega
 exact_mod_cast h₁.le
def grossI(h z k n:ℕ):=powerI z k n 4/normI h
def rawI(h z k f q n:ℕ):=
 powerI z k n 4*f/(normI h*q)
def centerI(h z k f q n:ℕ):=
 powerI (z*(2*f)-q) (k*(2*f)) n 4*f/(normI h*(2*f)^4*q)
theorem normI_pos(hh:0<h):0<normI h:=by unfold normI;positivity
theorem grossI_ok(hh:0<h)(hk:0<k)(z n:ℕ):
  Step (grossI h z k n) (gross h z k n):=by
 rw[grossI,gross_score hk]
 exact band_div _ (normI_pos hh)
theorem rawI_ok(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (rawI h z k f q n) (gross h z k n/((q:ℚ)/f)):=by
 rw[rawI,gross_score hk]
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=band_div (powerI z k n 4*f) (Nat.mul_pos (normI_pos hh) hq)
 simpa only[Nat.cast_mul] using he
theorem centerI_ok(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (centerI h z k f q n) (basic h z k ((q:ℚ)/f) n):=by
 rw[centerI,basic,div_div,show(q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring,
  gross_shift hk hf]
 have hx:=normI_pos hh
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=band_div (powerI (z*(2*f)-q) (k*(2*f)) n 4*f)
  (show 0<normI h*(2*f)^4*q by positivity)
 simpa only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he
end
end Scalar7109.Tests
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71
noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
section
variable{A f κ k h:ℕ}{x:ℚ}
def premI(h z k n:ℕ):=
 (z*powerI z k n 3-powerI z k n 4)/(6*720*k*h^2)+1
theorem premI_ok(hh:0<h)(hk:0<k)(z n:ℕ):
  premium h z k n≤premI h z k n:=by
 have he:=(band_div (z*powerI z k n 3-powerI z k n 4)
  (show 0<6*720*k*h^2 by positivity)).2
 rw[premI,Nat.cast_add,Nat.cast_one]
 refine le_trans ?_ he
 rw[premium,←powerI_score hk (Or.inl rfl),←powerI_score hk (Or.inr rfl),
  cast_pospart,Nat.cast_mul]
 simp only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)
def budget:=2319195895333545969122
theorem budget_lt:(budget:ℚ)<longSum:=by norm_num[budget,longSum]
def pay(A a κ d f:ℕ):=(budget-A-a-2)*d/(κ*f)
theorem pay_ok(hd:0<d)(hf:0<f)(ha:A+a+2≤budget)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*pay A a κ d f/((d:ℚ)/f)<longSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:pay A a κ d f*(κ*f)≤(budget-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(pay A a κ d f:ℚ)*(κ*f)≤((budget-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*pay A a κ d f/((d:ℚ)/f)≤((budget-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((budget-A-a-2:ℕ):ℚ)=(budget:ℚ):=by
  exact_mod_cast (show A+a+2+(budget-A-a-2)=budget by omega)
 linarith only[ha',hx.2,ht',budget_lt]
end
section
variable{A f κ k h p q:ℕ}{x y:ℚ}
def premiumOK(b p t q d:ℕ):=
 p≤t∨p^2*q≤4*b*t*d
instance:Decidable (premiumOK b p t q d):=by unfold premiumOK;infer_instance
theorem premiumOK.sound(ht:premiumOK b p t q d)(hf:0<f)
  (hp:x≤p)(hx:0≤x)(hb:Step b y):
  x≤t∨x^2*((q:ℚ)/f)≤4*y*t*((d:ℚ)/f):=by
 rcases ht with ht|ht
 · left;exact hp.trans (by exact_mod_cast ht)
 right
 rw[←mul_div_assoc,←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have ht':(p:ℚ)^2*q≤4*(b:ℚ)*t*d:=by exact_mod_cast ht
 exact(mul_le_mul_of_nonneg_right (sq_le_sq₀ hx (hx.trans hp) |>.mpr hp)
  (Nat.cast_nonneg q)).trans (ht'.trans
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb.1 (by norm_num)) (Nat.cast_nonneg t)) (Nat.cast_nonneg d)))
def centeredI(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤budget∧premiumOK b (premI h z g n) (pay A b κ d f) q d
instance:Decidable (centeredI A h k c z d f κ n):=by
 unfold centeredI;dsimp only;infer_instance
theorem add_ratio(hf:0<f)(c d:ℕ):
  (((c*f+d:ℕ):ℚ)/f)=c+(d:ℚ)/f:=by
 push_cast
 rw[add_div,mul_div_cancel_right₀ _ (by positivity)]
theorem centeredI.sound(hg:centeredI A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ longSum:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (pay_ok hd hf ha hb κ)
end
section
variable{A f κ k h p q e:ℕ}{x y:ℚ}
theorem surcharge(hx:Step u x)(hy:Step v y)
  (he:d*(u+1)≤d*(e*v)+p):
  d*(x-e*y)≤(p:ℚ):=by
 have he':(d:ℚ)*(u+1)≤d*(e*v)+p:=by exact_mod_cast he
 have h₁:=mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℚ) d)
 have h₂:=mul_le_mul_of_nonneg_left hy.1 (show 0≤(d:ℚ)*e by positivity)
 linarith only[he',h₁,h₂]
def insideI(a h k c z d f n t e:ℕ):=
 d*(a+1)≤d*(e*rawI h z (k+e*c) f (c*f+e*d) n)+t*c*e*(e-1)*f
def outsideI(h k c z d f n t e:ℕ):=
 d*(grossI h z (k+c) n+1) ≤
  d*grossI h z (k+e*c) n+t*c*(c*f+d)*e*(e-1)
instance:Decidable (insideI a h k c z d f n t e):=by unfold insideI;infer_instance
instance:Decidable (outsideI h k c z d f n t e):=by unfold outsideI;infer_instance
theorem insideI.sound(hg:insideI (rawI h z (k+c) f (c*f+d) n) h k c z d f n t e)
  (hh:0<h)(hk:0<k)(hd:0<d)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(gross h z (k+c) n/(c+(d:ℚ)/f)-e*gross h z (k+e*c) n/(c+e*((d:ℚ)/f))) ≤
   (t:ℚ)*c*e*((e:ℚ)-1):=by
 have hi:=surcharge (rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n)
  (rawI_ok hh (show 0<k+e*c by omega) hf (show 0<c*f+e*d by positivity) z n)
  (d:=d) (e:=e) (p:=t*c*e*(e-1)*f) hg
 rw[add_ratio hf,add_ratio hf] at hi
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 simpa only[←mul_div_assoc] using hi
theorem outsideI.sound(hg:outsideI h k c z d f n t e)(hh:0<h)
  (hk:0<k)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(gross h z (k+c) n-gross h z (k+e*c) n) ≤
   (t:ℚ)*c*(c+(d:ℚ)/f)*e*((e:ℚ)-1):=by
 have hg':=hg
 unfold outsideI at hg'
 have hi:=surcharge (grossI_ok hh (show 0<k+c by omega) z n)
  (grossI_ok hh (show 0<k+e*c by omega) z n)
  (d:=d) (e:=1) (p:=t*c*(c*f+d)*e*(e-1)) (by simpa using hg')
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[one_mul] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 refine hi.trans_eq ?_
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 field_simp
end
section
variable{A f κ k h:ℕ}
def splitI(A h k c z d f κ n m l:ℕ):=
 let b:=rawI h z (k+c) f (c*f+d) n
 let t:=pay A b κ d f
 0<c∧2≤ m∧A+b+2≤budget ∧
  check (fun i=>decide (insideI b h k c z d f n t (i+2))) (m-2)=true ∧
  (m≤l→ outsideI h k c z d f n t m)
instance:Decidable (splitI A h k c z d f κ n m l):=by unfold splitI;dsimp only;infer_instance
theorem splitI.sound(hg:splitI A h k c z d f κ n m l)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f):
  Valid h k c z ((d:ℚ)/f) n l A κ longSum:=by
 obtain⟨hc,hm,ha,hi,ho⟩:=hg
 have hb:=rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 rw[add_ratio hf,Nat.cast_add] at hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 refine(split_bound (by positivity:(0:ℚ)<c) hr (by positivity:(0:ℚ)<h) hm
  (Nat.cast_nonneg (pay A (rawI h z (k+c) f (c*f+d) n) κ d f))
  ?_ ?_).valid hr (pay_ok hd hf ha hb κ)
 · intro e he he'
   obtain⟨i,rfl⟩:∃i,e=i+2:=⟨e-2,by omega⟩
   exact insideI.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
 exact fun hm'=>(ho hm').sound hh hk hf hm
def validI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j≤2 then centeredI A h k c z d f κ n else splitI A h k c z d f κ n (j-2) l)
instance:Decidable (validI A h k c z d f κ n l j):=by unfold validI;infer_instance
theorem validI.sound(hg:validI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ longSum:=by
 obtain⟨hh,hk,hd,hf,he⟩:=hg
 split at he
 · exact centeredI.sound he hh hk hd hf l
 exact splitI.sound he hh hk hd hf
end
section
variable{f κ p q ε:ℕ}
theorem density_eq(n f:ℕ):density f n=(↑(720*n:ℕ):ℚ)/f:=by
 rw[density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]
theorem marginI(hf:0<f)(hq:0<q)
  (hh:117717*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f)):
  117717*(y:ℚ)*(p/q)*(density f n+κ/2)≤(ε:ℚ)^2*f:=by
 have he:117717*(y:ℚ)*p*(2*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*2*f):=by exact_mod_cast hh
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
theorem horizontalI(hq:0<q)(hh:148216*20*q≤p*s):
  ((148213+3:ℕ):ℚ)*20≤(p:ℚ)/q*s:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
theorem verticalI(hq:0<q)(hh:63003*q≤p*v):
  ((63000+3:ℕ):ℚ)≤(p:ℚ)/q*v:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
end
section
variable{f κ p q ε:ℕ}
def gateI(b u r t z n m s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 148216 63003
 0<b∧0<u∧z*b≤148213∧z*u≤63000 ∧
  33*vRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧148216*20*q≤p*s∧63003*q≤p*vRate u ∧
  117717*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f) ∧
  validI (occI 148213 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ 148213 m j
instance:Decidable (gateI b u r t z n m s f κ ε p q j):=by
 unfold gateI;dsimp only;infer_instance
theorem gateI.sound(hg:gateI b u r t z n m s f κ ε p q j):
  Gate 148213 63000 b u r t z n m s f κ ε ((p:ℚ)/q) longSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_⟩
 · rw[←hv_eq hs]
   exact_mod_cast hg'.1
 · rw[←mv_eq hs]
   exact_mod_cast hk
 · rw[←mv_eq hs]
   exact marginI hg'.2.2.2.1 hq he
 rw[←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 148216 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   148213 m (occI 148213 63000 b u r t z) κ longSum:=validI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
end
section
structure Window where
 lo:ℕ
 hi:ℕ
 left:ℕ
 right:ℕ
 eps:ℕ
 first:ℕ
 last:ℕ
variable{D:Window}{f:ℕ}
def windowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (148216*20*v) (63003*s)
 let q:=s*v
 D.hi≤229∧0<D.eps ∧
  gateI D.lo u r t z n D.hi D.left f κ D.eps p q D.first ∧
  gateI D.hi u r t z n D.hi D.right f κ D.eps p q D.last
instance:Decidable (windowI D u r t z n f):=by
 unfold windowI;dsimp only;infer_instance
theorem windowI.sound(h:windowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  Licensed 148213 63000 b u r t z n f longSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact Licensed.between h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
def light(l u r t z:ℕ):=
 0<l∧0<u∧z*l≤7619∧z*u≤3284 ∧
  occI 7619 3284 l u r t z*47215<40148294330581605109
instance:Decidable (light l u r t z):=by unfold light;infer_instance
theorem light.sound(h:light l u r t z)(hl:l≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)<shortSum:=by
 obtain⟨hb,hu,ha,hw,hh⟩:=h
 refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
 rw[←occI_eq hb hu ha hw,shortSum,lt_div_iff₀ (by norm_num)]
 exact_mod_cast hh
theorem fee_mono(h:b≤v)(u:ℕ):fee b u b u≤fee v u v u:=by
 unfold fee mv originRate
 dsimp only
 gcongr
end
section
variable{D:Window}{foreign:Bool}{L:List Window}
def prize(W:Trial)(foreign:Bool)(u:ℕ):=W.price (if foreign then 2*u else u)
def testI(W:Trial)(foreign:Bool)(u:ℕ)(D:Window):=
 let n:=prize W foreign u
 if foreign=true∧D.first=0 then Below D.hi u D.hi u n
 else if foreign=false∧light D.lo u W.r W.t W.z then
  windowI D u W.r W.t W.z n (shortPrice u)
 else windowI D u W.r W.t W.z n (117717^2)
instance:Decidable (testI W foreign u D):=by unfold testI;dsimp only;infer_instance
def allowed(W:Trial)(foreign:Bool)(u b:ℕ):=
 let n:=prize W foreign u
 if foreign then discard b u<n∨Plain b u W.r W.t W.z n
 else Afford b u W.r W.t W.z n
theorem testI.sound(h:testI W foreign u D)
  (hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):allowed W foreign u b:=by
 unfold testI at h
 dsimp only at h
 split at h
 · rename_i hh
   rw[allowed,hh.1]
   left
   exact Below.sound (lt_of_le_of_lt (fee_mono hv u) (by simpa[hh.1] using
    (show fee D.hi u D.hi u<720*prize W foreign u from h)))
 split at h
 · rename_i hh
   rw[hh.1] at h ⊢
   exact Or.inr ⟨hh.2.sound hl,h.sound hu hl hv⟩
 have he:Plain b u W.r W.t W.z (prize W foreign u):=by
  simpa only[Plain,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
 cases foreign
 · exact Or.inl he
 exact Or.inr he
def coverI(W:Trial)(foreign:Bool)(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧testI W foreign u D) && coverI W foreign u v (D.hi+1) L
theorem covered(h:coverI W foreign u v l L=true)
  (hu:3≤u)(hl:l≤b)(hv:b≤v):allowed W foreign u b:=by
 induction L generalizing l with
 | nil=>
  have:=of_decide_eq_true (show decide (v<l)=true from h)
  omega
 | cons D L ih=>
  rw[coverI,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases le_or_gt b D.hi with he|he
  · exact h.1.2.sound hu (h.1.1.trans hl) he
  exact ih h.2 he
end
section
variable{foreign:Bool}{L M:List (List Window)}
def weightI(foreign:Bool)(u:ℕ):=if foreign then 2*u else u
def upperI(W:Trial)(foreign:Bool):=if foreign then (97-W.r)/2 else 97-W.r
def lowerI(W:Trial)(foreign:Bool)(u:ℕ):=
 if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)
def scanI(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (40<weightI foreign i+W.t)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanI W foreign (i+1) M
def scanChunk(W:Trial)(foreign:Bool)(stop:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (i=stop)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanChunk W foreign stop (i+1) M
theorem scanJoin{j:ℕ}
  (h:scanChunk W foreign j i L=true)(g:scanI W foreign j M=true):
  scanI W foreign i (L++M)=true:=by
 induction L generalizing i with
 | nil=>
  rw[scanChunk,decide_eq_true_eq] at h
  rwa[List.nil_append,h]
 | cons x xs ih=>
  rw[scanChunk,Bool.and_eq_true] at h
  rw[List.cons_append,scanI,Bool.and_eq_true]
  exact⟨h.1,ih h.2⟩
theorem scan_ok(h:scanI W foreign i L=true)
  (hi:i≤u)(hu:3≤u)(hw:weightI foreign u+W.t≤40)
  (hl:lowerI W foreign u≤b)(hv:b≤upperI W foreign):
  allowed W foreign u b:=by
 induction L generalizing i with
 | nil=>
  rw[scanI,decide_eq_true_eq] at h
  unfold weightI at hw h
  split_ifs at hw h<;>omega
 | cons L M ih=>
  rw[scanI,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu hl hv
  exact ih h.2 he
def scans(W:Trial)(L M:List (List Window)):=
 decide (0<W.c) && scanI W false 3 L && scanI W true 3 M
theorem verify_trial(hp:trials.all checkProjection=true)(hw:W∈trials)(h:scans W L M=true):W.Checked:=by
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,complete_projection hp hw,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];clear * - he hl; omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];clear * - hu he hb; omega)
end
end Scalar7109.Tests
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71
noncomputable section
section
namespace Scalar7109.Biv
open Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem trunc_columns(hd:0<d)(a w n:ℕ):
  Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n:=by
 unfold Contact.columns
 symm
 refine sum_subset ?_ ?_
 · intro x hx
   obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
   exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
 intro x hx he
 obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
 apply Nat.sub_eq_zero_of_le
 by_contra! h
 apply he
 exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
  rw[mul_comm];exact h.le)),h₂⟩
def columnsFast(a w d n:ℕ):=
 let k:=min a (n/d)
 n*massFast k w-d*degFast k w
theorem columns_fast(hd:0<d)(ha:w≤a)(hw:d*w≤n):
  Contact.columns a w w d n=columnsFast a w d n:=by
 have hh:=(Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw[mul_comm];exact hw)
 rw[trunc_columns hd,linear_fast (le_min ha hh)
  (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
   (Nat.mul_div_le n d))]
 rfl
theorem sources:Contact.TwoSurpluses:=by
 constructor
 · rewrite [primary_cost,linear_fast Dp Dp]
   decide+kernel
 rewrite [cost_fast (by decide:63000≤148213) 110060,
  linear_fast (a:=148213) (w:=20813) Dp Dp,
  linear_fast (a:=146311) (w:=18851) Dp Dp,
  linear_fast (a:=144293) (w:=16757) Dp Dp,
  linear_fast (a:=142131) (w:=14495) Dp Dp,
  linear_fast (a:=139780) (w:=12003) Dp Dp,
  linear_fast (a:=137166) (w:=9164) Dp Dp,
  linear_fast (a:=134148) (w:=5673) Dp Dp,
  linear_fast (a:=146311) (w:=20813) Dp Dp,
  linear_fast (a:=144293) (w:=18851) Dp Dp,
  linear_fast (a:=142131) (w:=16757) Dp Dp,
  linear_fast (a:=139780) (w:=14495) Dp Dp,
  linear_fast (a:=137166) (w:=12003) Dp Dp,
  linear_fast (a:=134148) (w:=9164) Dp Dp,
  linear_fast (a:=130356) (w:=5673) Dp Dp,
  linear_fast (a:=148213) (w:=63000) Dp Dp]
 decide+kernel
end Scalar7109.Biv
end
section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
structure Plain(a w z p Y₀ m:ℕ):Prop extends Fit a w z p Y₀ where
 third_full:w≤z
 pair_full:w≤p
 bound:3*m+5*Y₀≤3*a+w
/-- Truncation only has to bound the effective gain, up to the remaining demand. -/
theorem edge_plain{A B C D T P W Z₀ J:ℕ}
  (hJ:J=C+2*D)(hS:B+2*C+3*D+s=W)
  (hA:T=min A s)
  (hw:0< m→3*(m+s)+8*J≤4*W)
  (hp:W≤P)(hz:W≤Z₀):
  m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))=m-edge T (Z₀-D):=by
 rcases Nat.eq_zero_or_pos m with he|he
 · simp[he]
 let U:=min m (edge T (Z₀-D))
 have h₁:U≤ m:=min_le_left ..
 have h₂:U≤3*T:=(min_le_right ..).trans (min_le_left ..)
 have h₃:=hw he
 have h₄:U≤Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)):=by
  have h₀:U+2*J≤W:=by clear * - hJ hA hw he h₂ h₃; omega
  unfold Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  repeat' first | apply le_min | rw[Nat.le_div_iff_mul_le Dp]
  all_goals omega
 have h₅:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤edge T (Z₀-D):=by
  let e:=min (Z₀-D) (P-(C+D))
  have he:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤Tickets.gain A B C s e:=min_le_left ..
  have ht:Tickets.gain A B C s e≤edge T e:=by
   rw[hA]
   rcases le_total A s with h|h
   · rw[min_eq_left h]
     exact min_le_left ..
   rw[min_eq_right h]
   exact(min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine(he.trans ht).trans ?_
  exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
 unfold U at h₄
 clear * - h₄ h₅; omega
theorem wide_split(hn:h+3*q≤3*n)(e:ℕ):
  (∑s∈range n,(h-level e s)) =
   (∑s∈range n,spent e q h s)+rowGain e h q:=by
 have ha:=row_split (show h≤n+h by omega) (show q≤n+h by omega) e
 rw[sum_range_add,sum_range_add] at ha
 have hl:(∑s∈range h,(h-level e (n+s)))=0:=by
  refine sum_eq_zero fun s _=> ?_
  unfold level;clear * - hn; omega
 have hr:(∑s∈range h,spent e q h (n+s))=0:=by
  refine sum_eq_zero fun s _=> ?_
  unfold spent level
  split<;>omega
 rwa[hl,hr,add_zero,add_zero] at ha
theorem on_row(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1)
  (ht:t≤a-w-i+s+j)
  (ht':min (a-w-i+s+j-t) s=q):
  Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
   height a w i j m-(s+edge q (z-d)):=by
 have ha:=h.tall
 have hw:=h.narrow
 have h₀:=h.bound
 have h₁:=h.pair_full
 have h₂:=h.third_full
 have hm:w+d-2*j-s+2*(j-2*d)+3*d+s=w:=by clear * - hi hj hd hs ht ht' ha hw; omega
 have hs':w-(w+d-2*j-s+2*(j-2*d)+3*d)=s:=by clear * - hm; omega
 rw[Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
 rw[edge_plain (W:=w) (P:=p) (Z₀:=z) (J:=j) (by clear * - hd hm hs'; omega) hm ht'.symm
  (by clear * - hi hj hd hs ht ht' ha hw h₀ hm hs'; omega) h₁ h₂]
 unfold height
 clear * - hi hd ht ha hw hm hs'; omega
theorem release_eq(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  Hinge.charge w z p m (point a w i j d s)=height a w i j m-ridge (z-d) s:=by
 have hh:=on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by clear * -; omega)
 simp only[Nat.sub_zero] at hh
 exact hh
theorem take_eq(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  paid a w z p Y₀ m (point a w i j d s) =
   if Y₀-i-j≤ s then height a w i j m-((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0:=by
 have ha:=h.tall
 have hw:=h.narrow
 simp only[paid,kept_iff h.toFit hi hj hd hs]
 split
 next hv=>
  have hdg:=(info h.toFit hi hj hd hs).1
  let r:=offset (a+w-Y₀) (a-i)
  have hr:a-w-i+s+j-r=s-(Y₀-i-j):=by unfold r offset;clear * - hi hj hs ha hw hv hdg; omega
  rw[charge,hdg]
  have hh:=on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;clear * - hi ha hw hv hr; omega)
   (by clear * - hv hr; omega)
  unfold ridge
  rw[←add_assoc,Nat.add_sub_of_le hv]
  exact hh
 rfl
theorem point_sum(h:Plain a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1):
  (∑s∈range (w+d-2*j+1),Hinge.charge w z p m (point a w i j d s)) =
   (∑s∈range (w+d-2*j+1),paid a w z p Y₀ m (point a w i j d s)) +
    rowGain (z-d) (height a w i j m) (Y₀-i-j):=by
 have hh:=h.bound
 have hw:=h.narrow
 have he:=wide_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
  (by unfold height;clear * - hi hj hh hw; omega) (z-d)
 refine(sum_congr rfl fun s hs=>release_eq h hi hj hd (mem_range.mp hs)).trans
  (he.trans (congrArg (fun n=>n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
 exact sum_congr rfl fun s hs=>(take_eq h hi hj hd (mem_range.mp hs)).symm
theorem displayed(h:Plain a w z p Y₀ m):
  (∑x∈(board w Y₀).image (display a w),Hinge.charge w z p m x) =
   (∑x∈(board w Y₀).image (display a w),paid a w z p Y₀ m x) +
   savings a w z Y₀ m:=by
 rw[sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
 unfold board savings
 simp only[sum_sigma,display]
 rw[←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun j hj=> ?_
 rw[←sum_add_distrib]
 exact sum_congr rfl fun d hd=>point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)
/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum(h:Plain a w z p Y₀ m):
  (∑x∈Hinge.pool a w z p,Hinge.charge w z p m x) =
   bill a w z p (a+w-Y₀) m+savings a w z Y₀ m:=by
 have hs:tiles a w z p (a+w-Y₀)⊆Hinge.pool a w z p:=by
  rw[tiles];exact filter_subset _ _
 have hp: ∑x∈Hinge.pool a w z p,paid a w z p Y₀ m x=bill a w z p (a+w-Y₀) m:=by
  rw[←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx=>by rw[paid,if_neg hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,if_pos hx]
 have hv:=board_inside h.toFit
 rw[←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
 exact congrArg (fun n=>n+_) (sum_congr rfl fun x hx=>off_board h.toFit
  (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
end Aster71.Bevel.Flat
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open Aster71
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
open Aster71.Biv
variable{Y₁ δ:ℕ}
theorem Plain.lower(h:Plain a w z p Y₀ m)(hh:n≤ m):Plain a w z p Y₀ n:=by
 have:=h.bound
 exact⟨h.toFit,h.third_full,h.pair_full,by clear * - hh this; omega⟩
theorem Plain.exact(h:Plain a w z p Y₀ m):
  bulk a w z p m=bill a w z p (a+w-Y₀) m+fastLine a w Y₀ m:=by
 have hz:surplus a w z Y₀ m=0:=by
  refine sum_eq_zero ?_
  rintro ⟨i,j,d,r⟩ hv
  have ht:=h.third_full
  have hr:=h.bound
  have hw:=h.narrow
  obtain⟨hi,hj,hd,hh⟩:=mem_pocket.mp hv
  have hl:corner a w z m ⟨i,j,d,r⟩=0:=by
   change height a w i j m-r-4*(z-d)=0
   unfold height;clear * - ht hr hw hi hd; omega
  rw[hl];rfl
 unfold bulk
 rw[Flat.charge_sum h,split_gain,hz,add_zero,fastLine_eq]
def easy(a w y m:ℕ):=3*w≤2*a∧2*y≤w∧3*m+5*y≤3*a+w
instance:Decidable (easy a w Y₀ m):=by unfold easy;infer_instance
theorem plain_of(h:easy a w Y₀ m):Plain a w w w Y₀ m:=by
 obtain⟨ha,hy,hm⟩:=h
 exact⟨⟨ha,hy,by clear * - hy; omega,by omega⟩,le_rfl,le_rfl,hm⟩
def check(p:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>p n && check p n
theorem checked{p:ℕ→Bool}(h:check p n=true)(hi:i<n):p i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[check,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · exact h.1
  exact ih h.2 he
def hotTest(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (w≤a∧costFast a w n≤n*massFast a w-degFast a w)
theorem hotTest_sound(h:hotTest a w m=true):
  ∃n,m≤n∧DoubleCut.BalancedC a w w w n:=by
 simp only[hotTest,decide_eq_true_eq] at h
 refine⟨max m (a+2*w),le_max_left ..,full_balance (by omega) le_rfl (z:=w) ?_⟩
 refine⟨le_max_right ..,?_⟩
 rw[cost_fast h.1,linear_fast h.1 (show 1*a≤max m (a+2*w) by omega),one_mul]
 exact h.2
def bulkTest(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧costFast a w m≤δ+costFast (a-b) (w-u) (m-j))
theorem bulkTest_sound(h:bulkTest b u a w m j δ=true):
  bulk a w w w m≤δ+bulk (a-b) (w-u) (w-u) (w-u) (m-j):=by
 simp only[bulkTest,decide_eq_true_eq] at h
 rw[full_bulk (by omega) le_rfl,full_bulk (by omega) le_rfl,cost_fast h.1,cost_fast h.2.1]
 exact h.2.2
def step(b u a w Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTest b u a w m j (income-out)
theorem step_sound(h:Plain a w w w Y₀ m)
  (h':Plain (a-b) (w-u) (w-u) (w-u) Y₁ (m-j))
  (he:step b u a w Y₀ Y₁ m j δ=true):
  bill a w w w (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (w-u) (w-u) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[step,Bool.and_eq_true,decide_eq_true_eq] at he
 have hb:=bulkTest_sound he.2
 rw[h.exact,h'.exact] at hb
 omega
/-- The global slope cutoff can be tightened beyond the range of the
closed local formula. At each contact order use the smallest enlarged frame
allowed by the two local estimates. The quotient map for that order uses
the same enlargement in its space of multiples. -/
def localTrim(b u a w y t:ℕ):=min y ((3*(a-b)+(w-u)-3*t)/5)
def localCap(b u a w y t:ℕ):=a+w-localTrim b u a w y t
def testOrder(b u a w y l t j δ:ℕ):=
 let z:=localTrim b u a w y t
 let v:=z+l-(b+u)
 decide (b+u≤l+z∧easy a w z t∧easy (a-b) (w-u) v (t-j)) &&
  step b u a w z v t j δ
def meter(b u a w y l m e δ:ℕ):=
 decide (b≤a∧u≤w∧l≤a+w-y) && hotTest (a-b) (w-u) m &&
 check (fun j=>testOrder b u a w y l (m-e*j) j δ) (b+u+1)
theorem local_fee[CharP k 2130706433](hH:H∈frame k b u u u l)
  (h:meter b u a w Y₀ l m e δ=true)
  (hp:Precision α β H j)(hj:j≤b+u)(d n:ℕ):
  finrank k ((stock k a w w w (a+w-Y₀) d n).map
   (modTestC H α β (a-b) (w-u) (w-u) (w-u)
    (localCap b u a w Y₀ (m-e*j)-l) (m-e*j)))≤δ:=by
 simp only[meter,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩:=h
 obtain⟨t,ht,hB⟩:=hotTest_sound ht
 have he:=checked hs (Nat.lt_succ_of_le hj)
 simp only[testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨⟨hz,hi,hv⟩,hs⟩:=he
 let z:=localTrim b u a w Y₀ (m-e*j)
 have hc:a+w-Y₀≤localCap b u a w Y₀ (m-e*j):=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':stock k a w w w (a+w-Y₀) d n ≤
   frame k a w w w (localCap b u a w Y₀ (m-e*j)):=by
  intro P hP
  obtain⟨h0,h1,h2,h3,h4⟩:=joint_box.mp (stock_le hP)
  exact joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
 have hx:=modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
  (show m-e*j-j≤t by clear * - ht; omega) _ hl'
 apply Nat.le_of_add_le_add_right
 refine hx.trans ?_
 have ea:=plain_of hi
 have ev:=plain_of hv
 unfold localCap
 rw[show a+w-z-l=a-b+(w-u)-(z+l-(b+u)) by clear * - hb hu hz; omega]
 exact step_sound ea ev hs
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
variable{Y₁ δ:ℕ}
theorem column_identity(ha:d*a≤n)(hb:easy a w (a+w-L) m):
  volume a w w w L d n+d*valueDegree a w w w L =
  n*valueCount a w w w L:=by
 have hf:=(plain_of hb).toFit
 have hm:Model a w w w:= .plain (by have:=hf.tall;omega) (by omega) le_rfl
 rw[valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
 have he:=sum_congr (s₁:=tiles a w w w L) (s₂:=tiles a w w w L) rfl
  (f:=fun x:Shape=>n-d*x.degree+d*x.degree) (g:=fun _=>n)
  (fun x hx=>Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans ha))
 rw[he,sum_const,smul_eq_mul,mul_comm]
def volumeTest(b u a w y l d n i δ:ℕ):=
 let r:=a+w-y
 decide (d*a≤n∧d*(a-b)≤n-i ∧
  easy a w (a+w-r) 0∧easy (a-b) (w-u) (a-b+(w-u)-(r-l)) 0 ∧
  262144*δ+(n-i)*valueCount (a-b) (w-u) (w-u) (w-u) (r-l)+d*valueDegree a w w w r <
  n*valueCount a w w w r+d*valueDegree (a-b) (w-u) (w-u) (w-u) (r-l))
def advantage(b u a w y l d n i δ:ℕ):=
 262144*δ+volume (a-b) (w-u) (w-u) (w-u) (a+w-y-l) d (n-i)<volume a w w w (a+w-y) d n
theorem volume_sound(h:volumeTest b u a w Y₀ l d n i δ=true):
  advantage b u a w Y₀ l d n i δ:=by
 simp only[volumeTest,decide_eq_true_eq] at h
 obtain⟨ha,hb,hf,hg,h⟩:=h
 have h₁:=column_identity ha hf
 have h₂:=column_identity hb hg
 unfold advantage
 clear * - h h₁ h₂; omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 [CharP k 2130706433]
theorem separate(hh:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hm:meter H.totalDegree (Raw.index H) a w Y₀ (topSlope H) m e δ=true)
  (hg:advantage H.totalDegree (Raw.index H) a w Y₀ (topSlope H) d n (altitude d H) δ):
  ∃F∈physical k a w w d n,¬H∣F∧congruent pin msg (fun i=>m-e*μ i) H F:=by
 have hf:H∈frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (topSlope H):=
  joint_box.mpr ⟨le_rfl,le_rfl,(index_caps H).1,(index_caps H).2,le_rfl⟩
 have h₀:volume a w w w (a+w-Y₀) d n≤262144*δ +
   finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n):=by
  let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
  let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
  let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
  let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
  have ht:=simultaneous (V:=stock k a w w w (a+w-Y₀) d n)
   (W:=reserveC pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n) (P:=T) f (by
    intro F hF hh
    refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
    obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
    exact⟨G,hg⟩)
  rw[stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _=>local_fee hf hm (hp i) (contact_bound hh (hp i).divides) d n
 by_contra! h
 have he:reserveC pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n ≤
   multipleC H a w w w (a+w-Y₀) (Raw.index H) (Raw.index H) (topSlope H) d n:=by
  intro F hF
  obtain⟨hs,hu⟩:=in_reserveC.mp hF
  apply factor_physicalC (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
  by_contra hn
  exact h F (stock_full hs) hn hu
 have h₁:=(Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
 exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))
end
end Aster71.Bevel.Flat
end
open Aster71
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
structure Source(ρ:K →+* k) (fam:Family) (R:Form k) (E:Type)
  [Field E][Algebra (Polynomial k) E]:Prop where
 seed:Seed fam (fieldJet E ρ fam) R
 fits:accepts (grid ρ) (word ρ fam) 72 R
 table:Nonempty (Concrete k fam (fieldJet E ρ fam))
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
theorem regular_section(h:Rich fam jets R H n)(g:Setup fam jets)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 have hf:toE F∈flat.frame E a w:=by
  rw[flat_mem,base_degree,base_index]
  exact full_box.mp hb
 have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hd:=flat.mem_frame.mp hH
 have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
  flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
 refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
  (flat.frame_mul hf hp) ?_ ?_)
 · intro he
   rcases h.full.prime.dvd_or_dvd he with h₁|h₂
   · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
   exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
 intro z hz'
 obtain⟨hl,he⟩:=mem_filter.mp hz'
 rw[map_mul,mul_eq_zero,pderiv_map]
 exact or_iff_not_imp_right.mpr fun ht=>
  read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable[CharP k 2130706433]
theorem remove_tall(hH:Atom R H)(hh:(H.totalDegree+Raw.index H)*178286≤altitude d H)
  (hf:F≠0)(ha:altitude d F< m*178286)(hp:accepts pin msg m F)
  (hb:F∈box k a w w):
  ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178286∧accepts pin msg n G:=by
 suffices ∀q,∀F∈box k a w w,F.totalDegree<q→F≠0 →
   ∀m,altitude d F< m*178286→accepts pin msg m F →
   ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178286∧accepts pin msg n G from
  this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
 intro q
 induction q with
 | zero=>exact fun _ _ h=>False.elim (Nat.not_lt_zero _ h)
 | succ q ih=>
  intro F hb hq hf m ha hp
  by_cases he:H∣F
  · obtain⟨G,rfl⟩:=he
    have hn:=right_ne_zero_of_mul hf
    have hr:=hH.prime.ne_zero
    rw[full_box,totalDegree_mul_of_isDomain hr hn,Aster71.Raw.index_mul hr hn] at hb
    rw[totalDegree_mul_of_isDomain hr hn] at hq
    rw[altitude_mul hr hn] at ha
    have hd:=hH.degree_pos
    refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
     (m-(H.totalDegree+Raw.index H)) ?_ ?_
    · rw[Nat.sub_mul]
      clear * - hh ha; omega
    intro i
    obtain⟨j,hj⟩:=precision_exists hH.native (pin i) (msg i)
    exact(pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH.native hj.divides) _)).trans
     (hj.cancel.mp (hp i))
  exact⟨F,hb,he,m,ha,hp⟩
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
def Fits(fam:Family)(d:ℕ):=
 ∀z∈fam.labels,(fam.g z).natDegree≤d
theorem chosen(ρ:K →+* k)(fam:Family)(hz:z∈fam.labels):
  ∃s:Finset I,s.card=178286 ∧
   ∀i∈s,((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i:=by
 obtain⟨s,hs,hc⟩:=fam.choose_hits hz
 refine⟨s,hc,fun i hi=> ?_⟩
 rw[grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
 rfl
theorem tall_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hh:(H.totalDegree+Raw.index H)*178286≤altitude d H)
  (hd:d≤131071)(ht:Fits fam d):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (97+H.totalDegree) (40+Raw.index H):=by
 obtain⟨G,hb,hn,t,hg,ha⟩:=remove_tall h.toAtom hh g.seed.ne
  ((altitude_mono hd R).trans_lt g.seed.height) g.fits
  (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
 obtain⟨table⟩:=g.table
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ _
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
  hs (μ:=fun _=>t) (H:=H) _ h₁
 · rw[sum_const,smul_eq_mul,hc,mul_comm]
   exact hg
 exact fun i=>⟨0,by rw[mul_zero,sub_zero];exact ha i⟩
theorem grid_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:Fits fam d)(hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom.native hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
structure GridCertificate(d b u n:ℕ):Prop where
 tall:Below b u (97+b) (40+u) n
 supply:∀L:ℕ,d*b≤L→ L≤(b+u)*178286 →
  ∃a w m e δ,Meter b u a w m e δ∧Gain d L b u a w m e δ∧Below b u (a+b) (w+u) n
theorem grid_reject(g:Source ρ fam R E)(h:Rich fam jets R H n)
  (hh:GridCertificate d H.totalDegree (Raw.index H) n)
  (hd:d≤131071)(hf:Fits fam d):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude d H
 · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=
  hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
 exact hc.sound.not_ge (grid_cost h g hf hm hg).le
end
end Scalar7109.Contact
end
open Aster71 (Family lifted)
noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{δ:ℕ}
def hot(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (costFast a w n≤n*massFast a w-degFast a w)
def meterTest(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (costFast a w (m-e*j) ≤
   δ+costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem hot_sound(ha:w≤a)(h:hot a w m=true):
  ∃n,m≤n∧Contact.Balanced a w n:=by
 let n:=max m (a+2*w)
 refine⟨n,le_max_left ..,le_max_right ..,?_⟩
 have hd:1*a≤n:=by unfold n;omega
 rw[cost_fast ha,linear_fast ha hd,one_mul]
 exact of_decide_eq_true h
theorem meter_sound(h:meterTest b u a w m e δ=true):
  Contact.Meter b u a w m e δ:=by
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,hot_sound ht hg,fun j h=> ?_⟩
 rw[cost_fast hw,cost_fast ht]
 exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))
end Scalar7109.Biv
end
end
