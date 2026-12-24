import ProximityPrize.SubmissionBinaryLower.GroupOfShallow45
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Exterior63
open Polynomial B6444Field B6407SeedResidue B6445Zero
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => (linear η high6)
local notation "Lo" => (linear η low6)
attribute [local irreducible] linear

private def vec53:List BF64:=[elt 10791671675667486613,elt 15333871742774600047,
 elt 4559076489600499328,elt 13685908500578007561]
private theorem hi53:readVec η 4 vec53 Hi=1:=by
 rw[read_linear,show dot 4 vec53 high6=1 by decide +kernel,map_one]
private theorem lo53_0:readVec η 4 vec53 (Lo^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 0 low6)=0 by decide +kernel,map_zero]
private theorem lo53_1:readVec η 4 vec53 (Lo^(2^1))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 1 low6)=0 by decide +kernel,map_zero]
private theorem lo53_2:readVec η 4 vec53 (Lo^(2^2))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 2 low6)=0 by decide +kernel,map_zero]
private theorem split53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048):
  ∃ w:F[X],jet S 4 3=(S.e*p^3)^256+w ∧
   w.natDegree=(denom S 4).natDegree+4224:=by
 let a:=S.e^S.ℓ
 let b:=p^S.ℓ
 let c:=a*b*(Lo*a)^2
 refine ⟨jet S 4 2*Lo+c,?_,?_⟩
 ·have uc:S.U^2=(Lo*a)^2+b^2:=by rw[f.eu,add_pow_char _ _ 2]
  have pure:(S.e*p^3)^256=a*b^3:=by
   unfold a b
   rw[f.len,mul_pow,←pow_mul,←pow_mul,show 3*256=256*3 by decide]
  rw[pure,jet,jet,show 4-3=1 by decide,pow_one,show 4-2=2 by decide,
   pow_succ S.U 2,uc,f.eu]
  change a*((((Lo*a)^2+b^2)*(Lo*a+b)))=a*b^3+(a^2*((Lo*a)^2+b^2)*Lo+c)
  unfold c
  ring
 have ld:(Lo).natDegree=128:=linear_degree η low6 7 (by decide) (by decide +kernel)
 have ln:Lo≠0:=by intro e;rw[e,natDegree_zero] at ld;omega
 have jd:(jet S 4 2).natDegree=(denom S 4).natDegree+4096:=
  f.jet_deg dt (by decide)
 have jn:jet S 4 2≠0:=by intro e;rw[e,natDegree_zero] at jd;omega
 have left:(jet S 4 2*Lo).natDegree=(denom S 4).natDegree+4224:=by
  rw[natDegree_mul jn ln,ld,jd]
 have right:c.natDegree<(denom S 4).natDegree+4224:=by
  have t:=f.top
  have da:a.natDegree=256*S.e.natDegree:=by unfold a;rw[natDegree_pow,f.len]
  have db:b.natDegree=256*p.natDegree:=by unfold b;rw[natDegree_pow,f.len]
  have ab:(a*b).natDegree≤a.natDegree+b.natDegree:=natDegree_mul_le
  have la:(Lo*a).natDegree≤128+a.natDegree:=natDegree_mul_le.trans (by rw[ld])
  unfold c
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow,denom_deg,f.len]
  omega
 rw[natDegree_add_eq_left_of_natDegree_lt (right.trans_eq left.symm),left]
private theorem mixed53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048) (d:S.e.natDegree≤1)
  (off:Offset53 S 256 4 Hi η vec53 6144) (no:¬Offset53 S 256 4 Hi η vec53 5888):
  ∃ V:ℕ,4224≤V∧V≤5888∧Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S 4
 let P:=(S.e*p^3)^256
 let H:=E*Hi+q
 have t:=f.top
 have pd:p.natDegree=S.e.natDegree+8:=by omega
 have pn:p≠0:=by intro e;rw[e,natDegree_zero] at pd;omega
 have dp:P.natDegree=E.natDegree+6144:=by
  unfold P E
  rw[natDegree_pow,natDegree_mul f.en (pow_ne_zero _ pn),natDegree_pow,pd,denom_deg,f.len]
  omega
 have pt0:Pattern 256 E P 0:=by
  refine ⟨fun i _ h=>False.elim (h (coeff_zero _)),?_⟩
  intro i ni
  rw[coeff_zero,mul_zero]
  apply pure_coeff (S.e*p^3) 8
  unfold E
  rw[denom_deg,f.len]
  omega
 obtain ⟨a,ad⟩:=pt.cancel pt0 5888 6144 dg dp (by decide)
  (by intro i lo hi;exact ⟨by omega,power_gap 12 i (by omega) (by omega)⟩)
 have an:a≠0:=by
  intro ha
  apply no
  refine ⟨q,g,z,pt,rd,?_⟩
  simpa only [ha,map_zero,zero_mul,add_zero] using ad
 obtain ⟨w,eq,wd⟩:=split53 η f dt
 let W:=H+C a*P
 let Q:=q+C a*jet S 4 3
 let A:=E*Hi+Q
 have id:A=W+C a*w:=by
  unfold A Q W H P
  rw[eq,mul_add]
  abel
 have mid:(C a*w).natDegree=E.natDegree+4224:=by rw[natDegree_C_mul an,wd]
 have ne:W.natDegree≠E.natDegree+4224:=by
  intro he
  exact power_gap 12 4224 (by decide) (by decide)
   ((pt.add (pt0.scale a)).degree 4224 he (by decide) (by decide))
 have low:E.natDegree+4224≤A.natDegree:=by
  rw[id]
  rcases lt_or_gt_of_ne ne with sm|lg
  ·rw[natDegree_add_eq_right_of_natDegree_lt (sm.trans_eq mid.symm),mid]
  rw[natDegree_add_eq_left_of_natDegree_lt (mid.trans_lt lg)]
  exact lg.le
 have high:A.natDegree≤E.natDegree+5888:=by
  rw[id]
  exact (natDegree_add_le _ _).trans (max_le ad (by rw[mid];omega))
 have qpack:Packed S 0 (4*S.ℓ) 0 Q:=z.add ((f.jet_pack (by decide)).scale a)
 let V:=A.natDegree-E.natDegree
 have hd:A.natDegree=E.natDegree+V:=by unfold V;omega
 exact ⟨V,by omega,by omega,f.axis53 rfl (by omega) (by omega) (by omega) qpack hd⟩
private theorem step53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048) (d:S.e.natDegree≤1):
  ∃ V:ℕ,16≤V∧(V≤1792∨2304≤V∧V≤3840∨4224≤V∧V≤5888∨6400≤V∧V≤7936)∧
   Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
 have pd:p.natDegree<16:=by omega
 have hd:(Hi).natDegree≤8192:=linear_degree_le η high6 13 (by decide)
 have st:=f.start53 (sparse_linear η high6) hd (hi53 η) 4
 have st2:=f.reduce53 (sparse_linear η low6) dt 2 (by decide)
  (lo53_2 η) 7936 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
 by_cases mid:Offset53 S 256 4 Hi η vec53 4096
 ·have st1:=f.reduce53 (sparse_linear η low6) dt 1 (by decide)
   (lo53_1 η) 3840 mid (by decide) (by decide) (by
    intro m lo hi
    exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
  by_cases sm:Offset53 S 256 4 Hi η vec53 2048
  ·have st0:=f.reduce53 (sparse_linear η low6) dt 0 (by decide)
    (lo53_0 η) 1792 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
   obtain ⟨V,l,u,_,a⟩:=f.finish53 rfl cc pd (by decide) st0
   exact ⟨V,l,Or.inl u,a⟩
  obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) st1
  refine ⟨V,l,.inr (.inl ⟨?_,u⟩),a⟩
  by_contra! hV
  exact sm (off.skip 2048 hV (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m lo (by omega)⟩))
 by_cases upper:Offset53 S 256 4 Hi η vec53 5888
 ·obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) upper
  refine ⟨V,l,.inr (.inr (.inl ⟨?_,u⟩)),a⟩
  by_contra! hV
  exact mid (off.skip 4096 hV (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m lo (by omega)⟩))
 by_cases special:Offset53 S 256 4 Hi η vec53 6144
 ·obtain ⟨V,l,u,a⟩:=mixed53 η f dt d special upper
  exact ⟨V,by omega,.inr (.inr (.inl ⟨l,u⟩)),a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) st2
 refine ⟨V,l,.inr (.inr (.inr ⟨?_,u⟩)),a⟩
 by_contra! hV
 exact special (off.skip 6144 hV (by
  intro m lo hi
  exact ⟨by omega,power_gap 12 m (by omega) (by omega)⟩))
private theorem dualLayers1 (f : Frame S 256 8192 Hi Lo p)
    (k c n r M : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c)
    (pos : 0 < r) (low : r ≤ 256)
    (high : k + 8192 + n * S.U.natDegree < (M + 1) * r)
    (count : (c + k + 1) * r < (n + 1) * (2 * (k + 1)))
    (pass : ∀ A1 A0 : F[X], A1.natDegree ≤ k → A0.natDegree ≤ k →
      S.U ∣ A1 * Hi + A0 → A1 = 0 ∧ A0 = 0) : Cut S M := by
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  obtain ⟨e0,e1⟩:=f.hiAxis61 dh (by decide) c cc
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree ≤ S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let u := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : F[X] :=
    Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val * u ^ z.1.val * S.U ^ (n - z.1.val)
  have pk (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : Packed S 1 (n * S.ℓ) (c + k) (B z) := by
    have p1 : Packed S 1 0 c (Hi ^ z.2.1.val) := by
      have hz : z.2.1.val = 0 ∨ z.2.1.val = 1 := by omega
      rcases hz with h0 | h1
      · rw [h0, pow_zero]; exact e0
      · rw [h1, pow_one]; exact e1
    have p2 : Packed S 1 0 (c + k) (Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by have := z.2.2.isLt; omega)
    have q := (p2.mul (pv.pow z.1.val)).mul (pu.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at q
    rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)] at q
    exact q
  have top (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : (B z).natDegree ≤ k + 8192 + n * S.U.natDegree := by
    have d1 : z.2.1.val ≤ 1 := by omega
    have d2 : z.2.2.val ≤ k := by have := z.2.2.isLt; omega
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    refine Nat.add_le_add ?_ ?_
    · apply natDegree_mul_le.trans
      rw [natDegree_pow, dh, natDegree_X_pow]
      omega
    · have h1 : (u ^ z.1.val).natDegree ≤ z.1.val * S.U.natDegree := by
        rw [natDegree_pow]; exact Nat.mul_le_mul_left _ dv
      have h2 : (S.U ^ (n - z.1.val)).natDegree ≤ (n - z.1.val) * S.U.natDegree := by
        rw [natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2)
      rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)]
  have inj (w : Fin (n + 1) × Fin 2 × Fin (k + 1) → F) (ne : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let rA (j : Fin (n + 1)) (b : Fin 2) : F[X] := row (fun t => w (j, b, t))
    let W (j : Fin (n + 1)) : F[X] := rA j 1 * Hi + rA j 0
    have hW (j : Fin (n + 1)) (hd : S.U ∣ W j) : rA j 1 = 0 ∧ rA j 0 = 0 :=
      pass (rA j 1) (rA j 0) (row_deg _) (row_deg _) hd
    have hpass (j : Fin (n + 1)) (hd : S.U ∣ W j) : W j = 0 := by
      obtain ⟨h1, h0⟩ := hW j hd
      simp [W, h1, h0]
    intro zero
    have hsum : (∑ j : Fin (n + 1), W j * u ^ j.val * S.U ^ (n - j.val)) = 0 := by
      rw [← zero, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have mk (b : Fin 2) :
          (∑ t : Fin (k + 1), C (w (j, b, t)) * B (j, b, t)) =
            rA j b * Hi ^ b.val * u ^ j.val * S.U ^ (n - j.val) := by
        unfold rA row
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B; ring
      rw [mk 0, mk 1]
      unfold W; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]; ring
    have z := Pole53.layers f.un f.redU n W hpass hsum
    apply ne
    funext ⟨j, b, t⟩
    obtain ⟨h1, h0⟩ := hW j (by rw [z j]; exact dvd_zero _)
    fin_cases b
    · exact row_zero _ h0 t
    · exact row_zero _ h1 t
  have nc : (c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin 2 × Fin (k + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using count
  obtain ⟨g, gn, dg, w⟩ := interpolateWith S B 1 (n * S.ℓ) (c + k) r _ pk top inj (by rw [f.len]; exact low) nc
  exact ⟨r, pos, g, gn, dg.trans_lt high, w⟩

private theorem separate62 (y : ℕ) (lo : 1280 ≤ y) (dy : 256 ∣ y) (d : y ≠ 2048) (a : y ≠ 4096) (b : y ≠ 8192) :
    Function.Injective (fun z : Fin (1 + 1) × Fin (129 + 1) × Fin (0 + 1) × Fin (255 + 1) =>
      z.1.val * 8192 + z.2.1.val * y + z.2.2.1.val * 0 + z.2.2.2.val) := by
  have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 255) (lx : x' ≤ 255)
      (h : i * 8192 + j * y + x = i' * 8192 + j' * y + x') (li' : i' ≤ 1) : j ≤ j' := by
    by_contra! ne
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ne.le
    rw [hv, add_mul] at h
    have sm : v ≤ 6 := by
      by_contra! bad
      have bound : 7 * 1280 ≤ v * y := Nat.mul_le_mul bad lo
      omega
    have big : 1 ≤ v := by omega
    interval_cases v <;> omega
  rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
  simp only [Nat.mul_zero, add_zero] at eq
  have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw [le_antisymm jj jj'] at eq
  ext <;> dsimp only <;> omega

private theorem polePass63 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : B6445Zero.Joint S R)
    (pos : 0 < S.e.natDegree) (hi : S.U.natDegree ≤ 9344)
    (k : ℕ) (kr : k + max S.e.natDegree p.natDegree < R.card)
    (ku : k + (8319 + 164*S.U.natDegree)/256 < S.U.natDegree)
    (A B : F[X]) (da : A.natDegree ≤ k) (db : B.natDegree ≤ k)
    (dvd : S.U ∣ A * Hi + B) : A = 0 ∧ B = 0 := by
  have u : ∀ x:F, S.U.eval x = 0 → (A * Hi + B).eval x = 0 := by
    obtain ⟨Q,eq⟩ := dvd
    intro x hx
    rw [eq,eval_mul,hx,zero_mul]
  have z : A * p + B * S.e = 0 := by
    apply B6445Zero.vanish_on _ R
    · exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add da (le_max_right ..)))
        (natDegree_mul_le.trans (Nat.add_le_add db (le_max_left ..))))) kr
    intro x hx
    have j := (rt x hx).1
    have a := u x (rt x hx).2.1
    rw [f.ej,eval_add,eval_mul] at j
    rw [eval_add,eval_mul] at a
    rw [eval_add,eval_mul,eval_mul]
    linear_combination A.eval x*j+S.e.eval x*a-A.eval x*S.e.eval x*(Hi).eval x*CharTwo.two_eq_zero (R:=F)
  have zero : A = 0 := by
    by_contra an
    let T := S.U.roots.toFinset
    have card : T.card = S.U.natDegree := by
      rw [show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots (Narrow62.sep62 η f)),
        IsAlgClosed.card_roots_eq_natDegree]
    have good : B6445Zero.Joint S (T \ A.roots.toFinset) := by
      intro x hx
      obtain ⟨xT, xA⟩ := Finset.mem_sdiff.mp hx
      have vx : S.U.eval x=0 := (mem_roots f.un).mp (Multiset.mem_toFinset.mp xT)
      have ax : A.eval x≠0 := fun h=>xA (Multiset.mem_toFinset.mpr ((mem_roots an).mpr h))
      have a := u x vx
      have j := congrArg (eval x) z
      rw [eval_add,eval_mul] at a
      rw [eval_add,eval_mul,eval_mul,eval_zero] at j
      refine ⟨?_, vx, ?_⟩
      · apply mul_left_cancel₀ ax
        rw [f.ej,eval_add,eval_mul,mul_zero]
        linear_combination j+S.e.eval x*a-B.eval x*S.e.eval x*CharTwo.two_eq_zero (R:=F)
      intro h
      obtain ⟨C0,D0,cd⟩:=f.redU
      have e0:=congrArg (eval x) cd
      rw [f.len,eval_add,eval_mul,eval_mul,vx,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at e0
      exact zero_ne_one e0
    have c:=B6445Zero.cut_card (Pole53.at6_9344 η f pos hi) good
    have b:T.card ≤ (T \ A.roots.toFinset).card + A.roots.toFinset.card := Finset.card_le_card_sdiff_add_card
    have d:=A.roots.toFinset_card_le.trans (card_roots' A)
    omega
  rw [zero,zero_mul,zero_add] at z
  exact ⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩


private theorem at2048 (f:Frame S 256 8192 Hi Lo p)
  (e:S.e.natDegree=0) (dy:S.U.natDegree=2048):Cut S 1150:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+2048:=by omega
 have v:=(f.axes (T:=2048) (c:=8) e (by omega) (by omega)).2
 obtain ⟨V,lo,rg,w⟩:=step53 η f dt (by omega)
 by_cases sm:V≤127
 ·apply grid (flat S) (flat S) w 0 0 1 15 1 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 124 1 0 127 231 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide

theorem low_price63 [IsAlgClosed F] (f:Frame S 256 8192 Hi Lo p)
    {R:Finset F} (rt:Joint S R) (lo:1024<S.U.natDegree) (hi:S.U.natDegree<3840)
    (ep:0<S.e.natDegree → 2048≤S.U.natDegree):
    3*R.card≤2090+S.U.natDegree:=by
  have t:=f.top
  by_contra! bad
  by_cases large:3200≤S.U.natDegree
  · have cut:=dualLayers1 η f 1000 14 129 255 ((9192+129*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (Narrow62.pass62 η f rt large (by omega) 1000 (by omega) (by omega))
    have b:=cut_card cut rt
    omega
  by_cases pos:0<S.e.natDegree
  · have low:=ep pos
    have cut:=dualLayers1 η f 600 12 130 255 ((8792+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (polePass63 η f rt pos (by omega) 600 (by omega) (by omega))
    have b:=cut_card cut rt
    omega
  have e:S.e.natDegree=0:=by omega
  by_cases special:S.U.natDegree=2048
  · have b:=cut_card (at2048 η f e special) rt
    omega
  have cc:0+max 0 p.natDegree≤12:=by omega
  obtain ⟨u,v⟩:=f.axes (T:=S.U.natDegree) e (by omega) cc
  have cut:Cut S ((8447+129*S.U.natDegree)/248):=by
    apply grid u v (flat S) 1 129 0 255 248 _ (by decide) (by rw[f.len];decide)
    · exact separate62 _ (by omega) (by omega) special (by omega) (by omega)
    · omega
    · decide
  have b:=cut_card cut rt
  omega

theorem high_price63 (f:Frame S 256 8192 Hi Lo p)
    {R:Finset F} (rt:Joint S R) (lo:17920<S.U.natDegree) (hi:S.U.natDegree≤22784):
    3*R.card≤2090+S.U.natDegree:=by
  have t:=f.top
  have hd:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  by_cases sm:S.U.natDegree≤18344
  · have cut:=f.rectHiInner61 hd 2 3 1562 71 11 ((17946+3*S.U.natDegree)/11)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have b:=cut_card cut rt
    omega
  have cut:=f.rectHiInner61 hd 2 3 1960 89 11 ((18344+3*S.U.natDegree)/11)
    (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
  have b:=cut_card cut rt
  omega

theorem window63 [IsAlgClosed F] {B J D:F[X]} {R:Finset F} {m ex v off h:ℕ}
    (w:JetWindow63 B J D R m ex v off h) (bd:B.natDegree≤m+h):
    1977≤R.card ∧ R.card≤7490 ∧ m≤9949 ∧ 3840≤m+h := by
  obtain ⟨_,_,sub,η,S,p,g,f,_,_,_,dy,_,joint,_,miss,high,u,_,lb,ub,ep⟩:=w
  have hu:3840≤S.U.natDegree:=by
    by_contra! small
    have price:=low_price63 η f joint (by omega) small ep
    omega
  have hd:S.U.natDegree≤17920:=by
    by_contra! big
    have price:=high_price63 η f joint big ub
    omega
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Exterior63
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6444Field
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
open B6407NativePlace (nativeFiniteOneSites slope_fibre_zero_iff_of_positive)
theorem native_counts63 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {h off:ℕ} (w:NativeJetWindow63 D h off):
  1977≤(nativeFiniteOneSites D).card ∧ 1977≤D.n1 ∧ D.n1≤9949 ∧ 3840≤D.n1+h:=by
 obtain ⟨H,hn,eq,dh,jet⟩:=w
 have hb:(H*z43_poly (z43_sites D 1)).natDegree≤D.n1+h:=by
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg,z43_first]
  omega
 have bounds:=B6444Jet.Exterior63.window63 jet hb
 have many:=bounds.1.trans jet.2.2.1
 have sub:((z43_sites D 1).filter (fun x=>H.rootMultiplicity x=0)) ⊆
    (nativeFiniteOneSites D).map z43_node:=by
  intro x xc
  obtain ⟨xs,hx⟩:=Finset.mem_filter.mp xc
  have lead:=(z43_good S mid cap R T normal hn eq x xs hx).1
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp xs
  have ki:D.k i=1:=(Finset.mem_filter.mp hi).2
  have hv:((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0:=
   (rootMultiplicity_pos (z43_an D)).mp lead
  rw[eval_map_apply] at hv
  have az:=ι.injective (hv.trans (map_zero ι).symm)
  exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,
   (slope_fibre_zero_iff_of_positive (D:=D) i (by omega) (by omega)).mpr
    ⟨az,by simp[mid]⟩⟩,rfl⟩
 have fin:=Finset.card_le_card sub
 rw[Finset.card_map] at fin
 exact ⟨bounds.1.trans fin,many,bounds.2.2⟩
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem payment_or_counts63 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) ∨
  (1000000<S.card ∧ NativeResidual63 d.D ∧ 1977≤(nativeFiniteOneSites d.D).card ∧
   1977≤d.D.n1 ∧ d.D.n1≤9949 ∧ 3840≤d.D.n1+(8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176)):=by
 rcases payment_or_native_window63 price hq window geom derivativeGate plane native gap
    hz d low s mid clean R T normal den red stable with pay|⟨many,win⟩
 ·exact Or.inl pay
 refine Or.inr ⟨many,win,?_⟩
 obtain ⟨_,outside,_,jet,_⟩:=win
 exact B6445Zero.native_counts63 s mid low.orderCap R T normal jet
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
