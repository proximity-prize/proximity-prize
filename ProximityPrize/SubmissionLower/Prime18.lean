import ProximityPrize.SubmissionLower.Reach18
import ProximityPrize.SubmissionLower.RedRows18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{n b u q j:ℕ}
theorem Packet18.widebox(pkt:Packet18 E ρ fam F env)(a:Atom F H):
  PolyBox k 1100000000 (toE H):=by
 intro i
 obtain⟨p,hp,he⟩:=pkt.box a i
 exact⟨p,hp.trans (by decide),he⟩
def Bound18(b u q:ℕ):Prop:=
 ∀{k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  [IsAlgClosed k]{ρ:K →+* k}{fam:Family}{F H:Form k}
  {g:MidConcrete k fam (fieldJet E ρ fam)},Packet18 E ρ fam F g →
  Raw.Rich fam (fieldJet E ρ fam) F H (unit18*q) →
  H.totalDegree=b→Raw.index H=u→False
def ndl2(b u q:ℕ)(s:List Biv.Step):Bool:=
 decide (High18.Quote (117879^2) b u 303 132 (unit18*q+1)) &&
 High18.schedule b u (unit18*q+1) (132145*b) s
theorem naa3{s:List Biv.Step}(h:ndl2 b u q s=true):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hu
 subst b u
 rw[ndl2,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨hq,hs⟩:=h
 exact(High18.upper r.toAtom r.full g (p.widebox r.toAtom) p.fits r.large
  hq hs).not_ge (altitude_degree _ r.prime.ne_zero)
theorem nae4(hl:Reach18.High b u (unit18*q) j)
  (hs:Reach18.Simple b u (unit18*q) j)(hu:u≤17):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 exact Reach18.single hτ r g c.fixed (p.widebox r.toAtom) hl hu hs
open Banner Deck Plane in
theorem nDy1(hl:Reach18.High b 5 (unit18*q) j)
  (h₀:Reach18.Linear b 5 (unit18*q) j 6 1)
  (h₁:Reach18.Linear b 5 (unit18*q) j 5 2):Bound18 b 5 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b
 obtain⟨_,_,_,_,_,c,h₂,h₃⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₂ h₃
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 rw[←hi] at hl h₀ h₁
 have hh:=Reach18.straight hτ r g c.fixed (p.widebox r.toAtom) hl (by omega) hφ hf h₀ h₁
 have hw:WeightCap Fin.val (Raw.index H) (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H):=Finset.sup_le_iff.mp r.full.index.le
 have he:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3≤1:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have ho:Contact.ord x≤Raw.index H:=hw x hx
  rw[Contact.ord_eq] at ho
  omega
 omega
def Settled18(vs:List (ℕ×ℕ×ℕ)):Prop:=
 ∀t∈vs,Bound18 t.1 t.2.1 t.2.2
theorem join18{l r:List (ℕ×ℕ×ℕ)}(hl:Settled18 l)(hr:Settled18 r):
  Settled18 (l++r):=by
 intro v h
 rcases List.mem_append.mp h with h|h
 · exact hl _ h
 exact hr _ h
theorem naa1{l:List (ℕ×ℕ×ℕ)}(h:Bound18 b u q)(hl:Settled18 l):
  Settled18 ((b,u,q)::l):=by
 intro t ht
 rcases List.mem_cons.mp ht with rfl|ht
 · exact h
 exact hl _ ht
theorem nae2:Settled18 []:=fun _ h=>False.elim (List.not_mem_nil h)
end Aster71.Contact
end
