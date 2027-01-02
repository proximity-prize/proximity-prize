import ProximityPrize.SubmissionLower.ClaimIndex37p0x19
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace aaa.aeP
open aaq Finset aaq.gT8
namespace gT7
open gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infix:50 " ≤ₙ " => Nat.ble
variable {G : gUy} {V E : giA} {p : gUx} {l j g B U : ℕ}
  {R S : gwX} {A : gjB}
  {wide : Bool} {mode flag a : ℕ}

/- For fixed j,g the horizontal and vertical coordinates of the other
   rectangle enter the price through k and the available fee.  Along the
   diagonal k increases and the available fee decreases. -/
open gwU
section
variable {x y z c d f n u v r k w i : ℕ}
def gaW (x c z d f n l k u : ℕ) : Prop :=
  0 < u ∧ ∀ t : ℕ, gjH x k c z ((d:ℚ)/f) n t k u l

theorem gaW.of (h : bGl x k c z d f n u l = true) : gaW x c z d f n l k u := by
  have hh := bGl.sound h
  have hm := hh.2.2.2.2.1
  exact ⟨by omega,hh.sound⟩

theorem gaW.step (h : gaW x c z d f n l k u) (hr : k ≤ r) (hu : u+(r-k)*l ≤ v) :
    gaW x c z d f n l r v := by
  refine ⟨by have := h.1;omega,fun t => ?_⟩
  obtain ⟨ha,hb,a,hc,he⟩ := (h.2 t).weaken (Nat.cast_le.mpr hr) le_rfl le_rfl le_rfl
  have hq : (u:ℚ)+(r-k:ℚ)*l ≤ v := by rw [←Nat.cast_sub hr];exact_mod_cast hu
  refine ⟨ha,hb,a,hc,?_⟩
  linarith only [he,hq]

theorem gaW.link (h : gaW x c z d f n l k u) (h' : gaW x c z d f n l w v)
    (hr : k ≤ r) (hs : r ≤ w) (hk : k < w) (hb : (w-r)*u+(r-k)*v ≤ (w-k)*i) :
    gaW x c z d f n l r i := by
  have h₁ : (w:ℚ)-r ≥ 0 := sub_nonneg.mpr (Nat.cast_le.mpr hs)
  have h₂ : (r:ℚ)-k ≥ 0 := sub_nonneg.mpr (Nat.cast_le.mpr hr)
  have h₃ : (w:ℚ)-k > 0 := sub_pos.mpr (Nat.cast_lt.mpr hk)
  have hi : ((w:ℚ)-r)*u+((r:ℚ)-k)*v ≤ ((w:ℚ)-k)*i := by rw [←Nat.cast_sub hs,←Nat.cast_sub hr,←Nat.cast_sub hk.le];exact_mod_cast hb
  let a := ((w:ℚ)-r)/(w-k)
  let b := ((r:ℚ)-k)/(w-k)
  have ha : 0 ≤ a := div_nonneg h₁ h₃.le
  have hb' : 0 ≤ b := div_nonneg h₂ h₃.le
  have hsum : a+b=1 := by unfold a b; rw [←add_div];field_simp;ring
  have H (t : ℚ) : t = a*t+b*t := by rw [←add_mul,hsum,one_mul]
  have he : (r:ℚ) = a*k+b*w := by unfold a b;field_simp;ring
  have hp : a*u+b*v ≤ i := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ h₃,mul_comm (i:ℚ)]
    exact hi
  refine ⟨?_,fun t => (h.2 t).mix (h'.2 t) ha hb' hsum (H _) he (H _) (H _) (H _) he hp⟩
  have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.1 : ((1:ℕ):ℚ) ≤ u) ha
  have h₅ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h'.1 : ((1:ℕ):ℚ) ≤ v) hb'
  apply Nat.cast_pos (α:=ℚ) |>.mp
  norm_num at h₄ h₅
  linarith only [h₄,h₅,hp,hsum]

def aOe (V : giA) (K M : ℕ → ℕ → ℕ) (x c z d f n l : ℕ) : Bool :=
 let k := K V.b0 V.u0
 let w := K V.b1 V.u1
 let u := base x k c z d f n +ₙ 2 +ₙ k *ₙ l
 let v := base x w c z d f n +ₙ 2 +ₙ w *ₙ l
 let side := fun B U =>
   let r := K B U
   ((k +ₙ 1 ≤ₙ w) && ((w -ₙ r) *ₙ u +ₙ (r -ₙ k) *ₙ v ≤ₙ (w -ₙ k) *ₙ M B U)) ||
   bGl x r c z d f n (M B U) l
 bGl x k c z d f n u l &&
 ((u +ₙ (w -ₙ k) *ₙ l ≤ₙ M V.b1 V.u1) ||
 ((u ≤ₙ M V.b0 V.u0) && (v ≤ₙ M V.b1 V.u1) &&
 bGl x w c z d f n v l && side V.b0 V.u1 && side V.b1 V.u0))

theorem aOe.ok {K M : ℕ → ℕ → ℕ} (h : aOe V K M x c z d f n l = true)
    (hK : ∀ b u b' u', b ≤ b' → u ≤ u' → K b u ≤ K b' u')
    (hM : ∀ b u b' u', b ≤ b' → u ≤ u' → M b' u' ≤ M b u)
    (hb : V.b0 ≤ V.b1) (hu : V.u0 ≤ V.u1) :
    vertices V (fun b u => gaW x c z d f n l (K b u) (M b u)) := by
  let k := K V.b0 V.u0
  let w := K V.b1 V.u1
  let u := base x k c z d f n + 2 + k*l
  let v := base x w c z d f n + 2 + w*l
  simp only [aOe,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
  obtain ⟨h₀,h₁⟩ := h
  have low : gaW x c z d f n l k u := gaW.of h₀
  rcases h₁ with h₁|⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩
  · have get {b g : ℕ} (he : V.has b g) : gaW x c z d f n l (K b g) (M b g) := by
      apply low.step (hK _ _ _ _ he.1 he.2.2.1)
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
        (hK _ _ _ _ he.2.1 he.2.2.2) _)) _) (h₁.trans (hM _ _ _ _ he.2.1 he.2.2.2))
    exact ⟨get ⟨le_rfl,hb,le_rfl,hu⟩,get ⟨le_rfl,hb,hu,le_rfl⟩,
      get ⟨hb,le_rfl,le_rfl,hu⟩,get ⟨hb,le_rfl,hu,le_rfl⟩⟩
  have high : gaW x c z d f n l w v := gaW.of h₃
  refine ⟨low.step le_rfl (by simpa [u,k] using h₁),?_,?_,high.step le_rfl (by simpa [v,w] using h₂)⟩
  · exact h₄.elim (fun t => low.link high (hK _ _ _ _ le_rfl hu) (hK _ _ _ _ hb le_rfl)
      t.1 t.2) gaW.of
  exact h₅.elim (fun t => low.link high (hK _ _ _ _ hb le_rfl) (hK _ _ _ _ le_rfl hu)
    t.1 t.2) gaW.of
end

open gUy
def a4T (G : gUy) (j g n B U : ℕ) :=
 giF *ₙ count G.fee j g B U -ₙ G.tax *ₙ (n *ₙ giF +ₙ 1)

def pivot (G : gUy) (V : giA) (p : gUx) (l : ℕ)
    (R : gwX) (j g : ℕ) : Bool :=
 let n := count R j g V.b0 V.u0
 let K := m p.v j g p.s
 (1 ≤ₙ n) && aOe V K (a4T G j g n) (h p.v j g p.s) (K G.r G.w)
   (K 144503 63003 +ₙ (p.base +ₙ p.aIb *ₙ n)) (720000000000000 *ₙ n)
   p.f (144500 /ₙ (G.r +ₙ V.b0) +ₙ 1) l

theorem pivot.sound (hp : pivot G V p l R j g = true)
    (hs : 33*p.v ≤ p.s) (hx : G.fee.x ≤ 0 ∧ G.fee.y ≤ 0)
    (hy : R.x = 0 ∧ R.y = 0) (hv : V.has B U) :
    G.Node V p l j g B U (R.eval j g B U) := by
  let n := count R j g V.b0 V.u0
  have hm : ∀ b u b' u', b ≤ b' → u ≤ u' → a4T G j g n b' u' ≤ a4T G j g n b u := by
    intro b u b' u' hb hu
    apply Nat.sub_le_sub_right
    apply Nat.mul_le_mul_left
    rw [count.eq,count.eq]
    have ht := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hb) hx.1
    have ht' := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hu) hx.2
    omega
  simp only [pivot,Bool.and_eq_true,Nat.ble_eq] at hp
  have hc := aOe.ok hp.2 (fun _ _ _ _ hb hu => gjO.asC hs le_rfl le_rfl hb hu) hm
    (hv.1.trans hv.2.1) (hv.2.2.1.trans hv.2.2.2)
  have aux {b u : ℕ}
      (hc : gaW (gjN p.v j g p.s) (gjO p.v j g p.s G.r G.w)
        (gjO p.v j g p.s 144503 63003 + (p.base + p.aIb*n)) (720000000000000*n)
        p.f (144500/(G.r+V.b0)+1) l (gjO p.v j g p.s b u) (a4T G j g n b u)) :
      G.Node V p l j g b u (R.eval j g b u) := by
    have hj : (R.eval j g b u).toNat = giF*n := by
      rw [show R.eval j g b u = R.eval j g V.b0 V.u0 by simp [gwX.eval,hy.1,hy.2]]
      exact count.eval ..
    obtain ⟨ht,hr,hz,hy',hh⟩ := gUu.aDU hj hp.1
    let x := G.fee.eval j g b u
    let y := G.tax * (n * giF + 1)
    have hf : x.toNat = giF * count G.fee j g b u := count.eval ..
    have haa : 0 < giF * count G.fee j g b u - y := hc.1
    have hq : (G.tax:ℤ) * (R.eval j g b u+1) = y := by
      dsimp only [y]; rw [hh]; push_cast; rfl
    have hnn : 0 ≤ G.fee.eval j g b u-G.tax*(R.eval j g b u+1) := by
      rw [hq]; change 0 ≤ x-y; omega
    have hs' : a4T G j g n b u = (G.fee.eval j g b u-G.tax*(R.eval j g b u+1)).toNat := by
      rw [hq]; change giF * count G.fee j g b u - y = (x-y).toNat;omega
    have hi := hc.2 V.b1
    rw [hs',←hy',←hz,of_nat hnn,Nat.cast_mul,of_nat ht.le,Nat.cast_ofNat,
      Nat.cast_add,gjR hs,gjS hs,gjS hs,gjS hs] at hi
    have eq : (((R.eval j g b u).toNat/giF:ℕ):ℚ) = ((R.eval j g b u):ℚ)/giF := by
      rw [eq_div_iff (show (giF:ℚ) ≠ 0 by norm_num [giF]),←Nat.cast_mul,hr,of_nat ht.le]
    refine ⟨Int.cast_pos.mpr ht,?_⟩
    unfold gUy.net
    rw [div_mul_eq_mul_div]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,eq,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hi
    exact hi
  obtain ⟨a,b,c,d⟩ := hc
  have hd : vertices V (fun B U => G.Node V p l j g B U (R.eval j g B U)) :=
    ⟨aux a,aux b,aux c,aux d⟩
  exact hd.all (fun ha hb => gUy.Node.other ha hb) hv

def gUz (G : gUy) (E V : giA) (p : gUx) (l : ℕ) (R : gwX) :=
 fuK E (pivot G V p l R)

theorem gUz.sound (h : gUz G E V p l R = true)
    (he : E.has j g) (hv : V.has B U) (hs : 33*p.v ≤ p.s)
    (hx : G.fee.x ≤ 0 ∧ G.fee.y ≤ 0) (hy : R.x = 0 ∧ R.y = 0) :
    G.Node V p l j g B U (R.eval j g B U) := by
  have hd : vertices E (fun j g => G.Node V p l j g B U (R.eval j g B U)) :=
    fuK.sound (fun _ _ hh => pivot.sound hh hs hx hy hv) h
  exact hd.all (fun ha hb => gUy.Node.axis ha hb) he

open gUy
def gUA (B : gUy) (E V : giA) (p : gUx) (L M : gwX) : Bool :=
  bmB E V p && (p.last ≤ₙ p.slope) &&
  gUz B E V p p.slope L && gUz B E V p p.last M

theorem gUA.pay {r w : ℕ} {see : Bool} {m : ℚ}
    (ht : gUA G E V p R S = true)
    (hx : G.fee.x ≤ 0 ∧ G.fee.y ≤ 0) (hR : R.x = 0 ∧ R.y = 0)
    (hS : S.x = 0 ∧ S.y = 0) (he : E.has j g) (hv' : V.has B U)
    (hmin : 0 < V.b0) (hb₀ : G.r ≤ r) (hu₀ : G.w ≤ w)
    (hlo : (R.eval j g B U:ℚ) ≤ m) (hhi : m ≤ (S.eval j g B U:ℚ))
    (hT : gWB j g p.s p.v p.f p.rate wide see) :
    ∃ μ, μ + G.tax*m ≤ G.fee.eval j g B U ∧ gjr wide see j g B U r w m μ := by
  simp only [gUA,bmB,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv,hs⟩,hf⟩,hr⟩,her⟩,hm⟩,hlast⟩,hh₁⟩,hh₂⟩ := ht
  change gXK p.pivot p.base p.aIb (p.rate*gjO p.v E.b1 E.u1 p.s 144503 63003*max (144503*20*p.v) (63003*p.s)) (gjO p.v E.b1 E.u1 p.s V.b1 V.u1) p.f (p.s*p.v) at hm
  let n := ⌊m⌋₊
  let l := R.eval j g B U
  let u := S.eval j g B U
  have hn' : m < (n:ℚ)+1 := Nat.lt_floor_add_one m
  have hd₁ := gUz.sound hh₁ he hv' hs hx hR
  have hd₂ := gUz.sound hh₂ he hv' hs hx hS
  have hnm : (n:ℚ) ≤ m := Nat.floor_le (hd₁.pos.le.trans hlo)
  have hlpos : 0 ≤ l := by exact_mod_cast hd₁.pos.le
  have hupos : 0 ≤ u := by exact_mod_cast hd₂.pos.le
  have hh₁ : (l.toNat:ℚ) ≤ m := (of_nat hlpos).le.trans hlo
  have hh₂ : (n:ℚ) ≤ (u.toNat:ℚ) := hnm.trans (hhi.trans_eq (of_nat hupos).symm)
  obtain ⟨x,y,hx,hy,hadd,hnc⟩ := giD (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
  rw [of_nat hlpos,of_nat hupos] at hnc
  have h₀ : gjH (gTX p.v j g p.s) (gjT p.v j g p.s B U)
      (gjT p.v j g p.s G.r G.w)
      (gjT p.v j g p.s 144503 63003 + line p.base p.aIb n) ((720/p.f)*n)
      (144500/(G.r+V.b0)+1) V.b1 (gjT p.v j g p.s B U) (G.net j g B U n)
      (x*p.slope+y*p.last) := by
    refine hd₁.bGl.between hd₂.bGl hx hy hadd ?_ ?_ ?_ ?_ (Nat.cast_le.mpr hlast)
    · unfold line
      rw [hnc]
      dsimp only [l,u]
      linear_combination -(gjT p.v j g p.s 144503 63003 + p.base)*hadd
    · rw [hnc]
      dsimp only [l,u]
      ring
    · unfold net
      rw [hnc]
      dsimp only [l,u]
      linear_combination ((G.fee.eval j g B U:ℚ) - G.tax)*hadd
    exact mul_le_mul_of_nonneg_left (hlo.trans hhi) (by positivity)
  have hl := Nat.cast_pos (α:=ℚ) |>.mp (show (0:ℚ) < n from hd₁.pos.trans_le
    (by rw [←of_nat hlpos];exact Nat.cast_le.mpr (Nat.le_floor hh₁)))
  refine ⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,line p.base p.aIb n,hnm,hT,?_⟩
  · unfold net
    linarith only [mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
  intro box l hg
  obtain ⟨hb,hb',hw,hw'⟩ := hv'
  have hd : 144500/(r+B) ≤ 144500/(G.r+V.b0) :=
    Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
  have hc := h₀.forward (gjT.asC hs le_rfl le_rfl hb₀ hu₀) le_rfl
    (Nat.succ_le_succ hd) hb'
  let a := max (144503*20*p.v) (63003*p.s)
  let q := p.s*p.v
  have hq : 0 < q := Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by decide) hv) hs) hv
  have h₁ : 144503*20*q ≤ a*p.s := by
    dsimp [q,a]
    exact (show 144503*20*(p.s*p.v) = 144503*20*p.v*p.s by ring).le.trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  have h₂ : 63003*q ≤ a*p.v := by
    rw [show 63003*q = 63003*p.s*p.v by unfold q; ring]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  have h₃ := Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
  have ha : 0 ≤ (a:ℚ)/q := by positivity
  refine ⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
  · rw [hg.volume_eq]
    exact h₀.pos
  · have heps : (0:ℚ) < line p.base p.aIb n := by unfold line;positivity
    refine ⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
    · rw [div_mul_eq_mul_div,le_div_iff₀ h₃]
      have h₄ := mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
      have h₅ := congrArg (fun x => ((a:ℚ)/q)*x) hg.hor
      linarith only [h₄,h₅]
    · rw [hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
      exact aSs hq h₂
    rw [hg.aDD,hg.aDD,←gjS hs,←gjS hs]
    apply gXJ hf hq
    have hg₁ := gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
    have hg₂ := gjO.asC hs he.2.1 he.2.2.2 hb' hw'
    have hv₁ := hm.sound n
    rw [Nat.cast_mul,Nat.cast_mul] at hv₁
    refine le_trans ?_ hv₁
    gcongr
  rw [hg.volume_eq,hg.aDD,hg.aDD,hg.aDD]
  intro J
  exact hc.valid


end gT7
end aaa.aeP
end
