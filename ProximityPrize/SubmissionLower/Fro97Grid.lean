import ProximityPrize.SubmissionLower.Fro97Bins

section MergedFro97Rank
/-! Transverse Taylor coefficients of sufficiently high residue degree
are jointly injective unless one of the common charts is available. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Fro97
open Koala6979.Part41 Koala6979.Part41.Pivot87 Koala6977.HigherDetect
noncomputable section
open Finset MvPolynomial Fro95 Koala6977.Shadow
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

def sharp (m:ℕ) (w:ℕ→ℕ) (k:ℕ):ℕ:=
  if K1.p ≤ k*m then charge w (k*m) / (m^4) else supportSize

theorem sharp_nochart [Infinite F] [CharP F K1.p] (hs:Smooth D)
    (hsRight:∀ i ∈ D.T,∃ f g:Jets F,f∈D.P i ∧ g∈D.P i ∧
      pderiv 2 f*pderiv 3 g - pderiv 3 f*pderiv 2 g ∉ D.P i)
    (hb:BankColumns J) (hc:J.card=supportSize)
    {r:Shape} {m:ℕ} (hm:0<m) (fit:Fits m r) (hno:¬Chart85 D r) (k:ℕ):
    ranks D J k≤sharp m (table (generous m)) k:=by
  classical
  have _:Fact (Nat.Prime K1.p):=⟨k1_p_prime⟩
  unfold sharp
  split
  next hp=>
    let a : Fin 4 → F := ![0,0,1,0]
    let b : Fin 4 → F := ![0,0,0,1]
    have det (i : ι) (hi : i ∈ D.T) : DetectFirst (D.P i) a b := by
      obtain ⟨f,g,hf,hg,hne⟩ := hsRight i hi
      have hd : dir a f*dir b g-dir a g*dir b f ∉ D.P i := by
        simpa only [a,b,dir2_99,dir3_99,mul_comm (pderiv 2 g) (pderiv 3 f)] using hne
      intro y hy ha hb l
      have _ := D.prime i hi
      exact derivative_of_square (D.P i) (pderiv l) hy
        (mem_square_of_directions (D.P i) (hs i hi).1 a b hf hg hd y hy ha hb)
    obtain ⟨V,hV,sub0,ons,rank⟩:=amplify D hb k m hm fit
    have sub:=sub0.trans fit.room
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    let L : V →ₗ[F] (↥(bins (generous m) (k*m)) → F):={
      toFun f z:=f.val.coeff (locate97 z.val)
      map_add' f g:=by ext z;simp
      map_smul' c f:=by ext z;simp}
    have inj:Function.Injective L:=by
      apply (injective_iff_map_eq_zero _).mpr
      intro f he
      apply Subtype.ext
      by_contra hn
      apply hno
      apply extract (sub f.property) hn
      intro x hx
      have _:=D.prime x hx
      apply frob_of_hasse K1.p 1 (P:=D.P x) (h:=2) (by decide)
        (by simpa using (hs x hx).1.le) (hs x hx).2.1
      intro α hα
      have h:∀e∈f.val.support,grade e<k*m:=by
        intro e hmem
        by_contra! hge
        have hbox : InBox (shape4 f.val) (generous m) := mem_box4Submodule_iff.mp (sub0 f.property)
        obtain ⟨wb',wj',wt'⟩:=held hmem hbox
        have hm' := slot_mem (generous m) (k*m) e wb' wj' wt' hge
        have hl:f.val.coeff (locate97 (slot e))=0:=congrFun he ⟨slot e,hm'⟩
        rw [locate_slot] at hl
        exact mem_support_iff.mp hmem hl
      exact (covered a b (ons f.val f.property) (thin f.val h) x hx).hasse
        (det x hx) α (p:=K1.p) (by simpa using hα)
    have hh:=LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_pi,Fintype.card_coe] at hh
    exact rank.trans (hh.trans (bins_card _ _))
  next _=>
    rw [←hc,←ranks_zero D J]
    exact ranks_anti D J (Nat.zero_le _)
end
end Fro97



end MergedFro97Rank

section MergedFro97Grid

/-! Compact table for the chosen projection. Only the sum of the
last two digits affects the triangular count. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
namespace Fro97
open Finset
def values : ℕ→ℕ
  | 0 => 62111964
  | 1 => 122845300
  | 2 => 182125510
  | 3 => 240037384
  | 4 => 296579962
  | 5 => 351808860
  | 6 => 405751406
  | 7 => 458397232
  | 8 => 509717170
  | 9 => 559766676
  | 10 => 608573014
  | 11 => 656135256
  | 12 => 594368295
  | 13 => 533924016
  | 14 => 474821960
  | 15 => 417034816
  | 16 => 360563448
  | 17 => 305352144
  | 18 => 251373480
  | 19 => 198637728
  | 20 => 147173960
  | 21 => 96926624
  | 22 => 47868360
  | _ => 0

private theorem h0:table (Fro95.generous 7949408) 0=values 0:=by decide +kernel
private theorem h1:table (Fro95.generous 7949408) 1=values 1:=by decide +kernel
private theorem h2:table (Fro95.generous 7949408) 2=values 2:=by decide +kernel
private theorem h3:table (Fro95.generous 7949408) 3=values 3:=by decide +kernel
private theorem h4:table (Fro95.generous 7949408) 4=values 4:=by decide +kernel
private theorem h5:table (Fro95.generous 7949408) 5=values 5:=by decide +kernel
private theorem h6:table (Fro95.generous 7949408) 6=values 6:=by decide +kernel
private theorem h7:table (Fro95.generous 7949408) 7=values 7:=by decide +kernel
private theorem h8:table (Fro95.generous 7949408) 8=values 8:=by decide +kernel
private theorem h9:table (Fro95.generous 7949408) 9=values 9:=by decide +kernel
private theorem h10:table (Fro95.generous 7949408) 10=values 10:=by decide +kernel
private theorem h11:table (Fro95.generous 7949408) 11=values 11:=by decide +kernel
private theorem h12:table (Fro95.generous 7949408) 12=values 12:=by decide +kernel
private theorem h13:table (Fro95.generous 7949408) 13=values 13:=by decide +kernel
private theorem h14:table (Fro95.generous 7949408) 14=values 14:=by decide +kernel
private theorem h15:table (Fro95.generous 7949408) 15=values 15:=by decide +kernel
private theorem h16:table (Fro95.generous 7949408) 16=values 16:=by decide +kernel
private theorem h17:table (Fro95.generous 7949408) 17=values 17:=by decide +kernel
private theorem h18:table (Fro95.generous 7949408) 18=values 18:=by decide +kernel
private theorem h19:table (Fro95.generous 7949408) 19=values 19:=by decide +kernel
private theorem h20:table (Fro95.generous 7949408) 20=values 20:=by decide +kernel
private theorem h21:table (Fro95.generous 7949408) 21=values 21:=by decide +kernel
private theorem h22:table (Fro95.generous 7949408) 22=values 22:=by decide +kernel

theorem tab (u:ℕ) (hu:u<23):table (Fro95.generous 7949408) u=values u:=by
  interval_cases u
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22

theorem price (k:ℕ):sharp 7949408 (table (Fro95.generous 7949408)) k=sharp 7949408 values k:=by
  unfold sharp
  split
  · apply congrArg (fun x:ℕ=>x/(7949408^4))
    unfold charge
    rw [tally_sum,tally_sum]
    apply sum_congr rfl
    intro u hu
    rw [tab u (mem_range.mp hu)]
  rfl
end Fro97



end MergedFro97Grid
