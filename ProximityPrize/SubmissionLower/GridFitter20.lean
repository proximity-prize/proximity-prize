import ProximityPrize.SubmissionLower.QuinticTopGridC2
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo.ahm.GridFitter20
open ahk.nTd ahk.Geo.ahm.ahl.vgh
private def stepX (K G x : ℕ) : ℕ :=
  Nat.div
    (Nat.add (Nat.sub G 1)
      (Nat.mul (Nat.mul K (Nat.mul x x)) (Nat.add 16384 (Nat.mul 10 x))))
    (Nat.mul K (Nat.add 24641536 (Nat.mul x (Nat.add 32768 (Nat.mul 15 x)))))
private def guessX (K G n p q : ℕ) : ℕ :=
  if Nat.blt n 142 then stepX K G (Nat.sub (Nat.mul 2 q) p)
  else
    force (if n=143 then stepX K G (stepX K G 1024) else q) fun r =>
    force (stepX K G r) fun s => stepX K G s
/- The guide is a deterministic supplier of witnesses. Small corrections
   in the last angular unit do not change the acceptance predicate. -/
private def refine20 (G K x : ℕ) : ℕ :=
  if Nat.blt (Nat.mul K (cubic x)) G then x
  else if Nat.blt (Nat.mul K (cubic (Nat.sub x 1))) G then Nat.sub x 1
  else
    force (stepX K G x) fun u =>
    if Nat.blt (Nat.mul K (cubic u)) G then u else Nat.sub u 1
private def choose20 (M D T h n p q : ℕ) : ℕ :=
  force D fun d => force T fun t =>
  force (Nat.mul d t) fun K =>
  if gate K M h t then 1024 else
  force (bdZ M h t) fun G =>
  force (guessX K G n p q) fun v =>
  force (refine20 G K v) fun x =>
  if Nat.blt x 1022 then x else
  if Nat.ble 1023 x then 1023 else
  if K*1023*(8900*1024+2000)+(t+1)*h*1000*1048576<M*h*h*1000*1048576
      then 1023 else 1022
private def hHP (M D T h x : ℕ) :=
  force D fun d => force T fun t =>
  force (Nat.mul d t) fun K =>
  if Nat.blt d 2130706433 && aNg d h x then
    if x=1024 then
      if gate K M h t then 0 else angle M d t h 0
    else if Nat.blt x 1024 && Nat.blt (Nat.mul K (cubic x)) (bdZ M h t) then
      let l := Nat.sub 1024 x
      Nat.add (Nat.mul K (Nat.mul l l)) (Nat.mul (Nat.add t 1) 1048576)
    else angle M d t h (1024-x)
  else angle M d t h (1024-x)
private theorem charge20_eq (M D T h x : ℕ) :
    hHP M D T h x = angle M D T h (1024-x) := by
  simp only [hHP,nTf]
  split
  · next hq =>
    rw [Bool.and_eq_true,Nat.blt_eq] at hq
    split
    · next hx =>
      subst x
      split
      · next hg => simp [angle,zero hq.1 hq.2 hg]
      · rfl
    · split
      · next hx =>
          rw [Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq] at hx
          rw [angle,if_pos (positive hq.1 hx.1 hq.2 hx.2),if_neg (by omega : 1024-x ≠ 0)]
          rw [Nat.mul_assoc (D*T)]
          rfl
      · rfl
  · rfl
/- The initial constant-geometry block can be checked directly whenever
   the first integer tangent proposal passes both exact inequalities.
   At its first failure resume the complete certified walk. -/
private def quick20 (M D T K h n p q : ℕ) : Option ℕ :=
  force (bdZ M h T) fun g =>
  force (guessX K g n p q) fun x =>
  if Nat.blt x 1022 && aNg D h x && Nat.blt (Nat.mul K (cubic x)) g then some x else none
private theorem quick20_valid {M D T h n p q x : ℕ}
    (hd : D<2130706433) (hx : quick20 M D T (D*T) h n p q = some x) :
    x < 1024 ∧ (page M).kgt D T h (1024-x) = true := by
  simp only [quick20,nTf] at hx
  split at hx
  · next hg =>
      simp only [Bool.and_eq_true,Nat.blt_eq] at hg
      injection hx with h'
      subst x
      have hs := hg.1.1.trans (show 1022<1024 by decide)
      exact ⟨hs,positive hd hs hg.1.2 hg.2⟩
  · contradiction
private def lead20 (M D T K s bound : ℕ) (adu : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => 1000000000000000000000000000000000000000000
  | n+1,h,p,q =>
    force (h+s) fun t =>
    if Nat.ble t bound then
      match quick20 M D T K h n p q with
      | none => adu (n+1) h p q
      | some x =>
        let l := 1024-x
        s*(K*l*l+(T+1)*1024^2) + lead20 M D T K s bound adu n t q x
    else adu (n+1) h p q
end ahk.Geo.ahm.GridFitter20
namespace ahk.Geo.ahm.ahl.Page.Fit20
open ahk.nTd ahk.Geo.ahm.ahl.vgh ahk.Geo.ahm.GridFitter20
private theorem link {l y : ℕ} (hl : l≤1024) (hy : 0<y) (aE7 : ℕ) :
    ∃ z, 1<z ∧ z%2048=l ∧ Page.advance z aE7=y := by
  by_cases hp : aE7=0
  · refine ⟨l+2048*y,by omega,by omega,?_⟩
    unfold Page.advance
    rw [show (l+2048*y)/2048=y by omega]
    simp [hp] <;> omega
  · refine ⟨l+2048*(32*y+31),by omega,by omega,?_⟩
    unfold Page.advance
    rw [show (l+2048*(32*y+31))/2048=32*y+31 by omega]
    simp only [hp,if_false]
    split_ifs <;> omega
def edge20 (a : Page) (i : ℕ) := min (a.D-5*i) ((a.W-i)/2)
def data20 (a : Page) (i j d : ℕ) : ℕ × ℕ :=
  let x := a.D-5*i-j
  let y := a.W-i-2*j
  let g := min (y+(d-j)) (x+2*d)
  (x+4*g,a.B+a.hi*(g-i)-a.lo*(i-g))
private def fee20 (a : Page) (i j m d x : ℕ) :=
  let t := data20 a i j d
  hHP a.M t.1 t.2 (a.cut+m+1) x
private theorem fee20_eq (a : Page) (ht : a.top=1336) (i j m d x : ℕ) :
    fee20 a i j m d x = a.anp i j m d (1024-x) := by
  have hp : a.kgt = (page a.M).kgt := by
    funext D T u l
    simp only [kgt,page,ht] <;> rfl
  simp only [fee20,charge20_eq,anp,hp]
  rfl
private def ubO (a : Page) (i j m : ℕ) :=
  let r := data20 a i j (edge20 a i-j)
  gate (r.1*r.2) a.M (a.cut+m+1) r.2
private def tauGuide (a : Page) :=
  if a.τ = 46683 then 2354 else if a.τ = 46699 then 46677 else if a.τ = 48359 then 48322 else a.τ
private def denGuide (a : Page) :=
  if a.τ = 46683 then 153 else if a.τ = 46699 then 3129 else if a.τ = 48359 then 2751 else a.c
private def fzT (a : Page) (code t : ℕ) :=
  if a.τ = 46683 then
    max ((a.τ*t-1)/a.c) ((2354*(t-code%16)-1)/153)
  else (tauGuide a*t-1)/denGuide a
private def nextAngle (a : Page) (code : ℕ) (i j m n p q : ℕ) :=
  let d := min (edge20 a i-j) (fzT a code (m+a.step))
  let r := data20 a i j d
  let x := choose20 a.M r.1 r.2 (a.cut+m+1) n p q
  if 0 < i+j then x else x-(((code/16) >>> (7*(143-n)))%128)
private def walk20 (a : Page) (code : ℕ) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => aPM
  | n+1,m,p,q =>
    if ubO a i j m then fee20 a i j m (edge20 a i-j) 1024 else
      let d := min (edge20 a i-j) ((a.τ*(m+a.step)-1)/a.c)
      force (nextAngle a code i j m n p q) fun x =>
      Nat.add (Nat.mul a.step (fee20 a i j m d x))
        (force (Nat.add m a.step) fun t => walk20 a code i j n t q x)
private theorem walk20_eq (a : Page) (code : ℕ) (ht : a.top=1336) (i j n m p q aE7 : ℕ) :
    ∃ z, 0<z ∧ a.scan i j n m z aE7 = walk20 a code i j n m p q := by
  induction n generalizing m p q aE7 with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    simp only [walk20,nTf,fee20_eq a ht]
    split
    · refine ⟨1,by decide,?_⟩
      rw [scan,if_pos rfl]
      rfl
    · let x := nextAngle a code i j m n p q
      obtain ⟨t,ht,ht'⟩ := ih (m+a.step) q x (1024-x)
      obtain ⟨z,hz,hz',hz''⟩ := link (show 1024-x≤1024 by omega) ht aE7
      refine ⟨z,by omega,?_⟩
      rw [scan,if_neg (by omega : z≠1),hz',hz'',ht']
      rfl
/- If δ ≤ j and the first horizontal capacity exceeds the second,
   the two branches of the geometry coincide at the latter capacity.
   Use this exact identity over the initial segment. -/
private def limit (a : Page) (i j : ℕ) :=
  if 0 < i+j ∧ a.W-i-2*j ≤ a.D-5*i-j then
    min ((j+1)*a.c/a.τ) ((j+1)*denGuide a/tauGuide a)
  else 0
private theorem bound_cut {j c t x : ℕ} (h : x ≤ (j+1)*c/t) :
    (t*x-1)/c ≤ j := by
  by_cases hc : c=0
  · subst c; simp
  have hx : t*x ≤ (j+1)*c := by
    by_cases ht : t=0
    · subst t; simp
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0<t)).mp h
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<c)).mpr
  have hp := Nat.mul_pos (show 0<j+1 by omega) (show 0<c by omega)
  change t*x-1 < (j+1)*c
  omega
private theorem data_early (a : Page) (i j d : ℕ)
    (h : a.W-i-2*j ≤ a.D-5*i-j) (hd : d ≤ j) :
    data20 a i j d = data20 a i j 0 := by
  simp only [data20,Nat.sub_eq_zero_of_le hd,Nat.zero_sub,Nat.add_zero,Nat.mul_zero]
  rw [min_eq_left (by omega : a.W-i-2*j ≤ a.D-5*i-j+2*d),min_eq_left h]
private def current (a : Page) (code : ℕ) (i j U V W xx yy zz : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => aPM
  | n+1,m,p,q =>
    force (Nat.add (Nat.add a.cut m) 1) fun h =>
    if gate W a.M h V then hHP a.M U V h 1024 else
    force (Nat.add m a.step) fun t =>
    if Nat.ble t zz then
      force (choose20 a.M xx yy h n p q) fun x =>
        Nat.add (Nat.mul a.step (hHP a.M xx yy h x)) (current a code i j U V W xx yy zz n t q x)
    else
      let d := min (edge20 a i-j) ((a.τ*t-1)/a.c)
      force (nextAngle a code i j m n p q) fun x =>
        Nat.add (Nat.mul a.step (fee20 a i j m d x)) (current a code i j U V W xx yy zz n t q x)
private def cached (a : Page) (code : ℕ) (i j n m p q : ℕ) :=
  let tail := data20 a i j (edge20 a i-j)
  let base := data20 a i j 0
  force tail.1 fun u => force tail.2 fun v => force (Nat.mul u v) fun w =>
  force base.1 fun x => force base.2 fun y => force (limit a i j) fun z =>
  current a code i j u v w x y z n m p q
set_option maxHeartbeats 70000 in
private theorem cached_eq (a : Page) (code : ℕ) (hs : 0<a.step) (i j n m p q : ℕ) :
    cached a code i j n m p q = walk20 a code i j n m p q := by
  unfold cached
  simp only [nTf]
  induction n generalizing m p q with
  | zero => rfl
  | succ n ih =>
    simp only [current,walk20,nTf,ih]
    by_cases h : Nat.ble (Nat.add m a.step) (limit a i j) = true
    · rw [if_pos h]
      rw [Nat.ble_eq] at h
      change m+a.step ≤ limit a i j at h
      unfold limit at h
      split at h
      · next hu =>
        rw [le_min_iff] at h
        have hd := data_early a i j _ hu.2 (le_trans (min_le_right (edge20 a i-j) _) (bound_cut h.1))
        have hg : fzT a code (m+a.step) ≤ j := by
          unfold fzT
          split
          · next ht =>
            rw [max_le_iff]
            refine ⟨bound_cut h.1, bound_cut ?_⟩
            have hl := h.2
            simp [denGuide,tauGuide,ht] at hl
            exact le_trans (Nat.sub_le _ _) hl
          · exact bound_cut h.2
        have hd' := data_early a i j _ hu.2 (le_trans (min_le_right (edge20 a i-j) _) hg)
        simp only [fee20,nextAngle,hd,hd',hu.1,if_true]
        rfl
      · change m+a.step ≤ 0 at h
        omega
    · rw [if_neg h]
      rfl
abbrev sane20 (a : Page) := a.top=1336 ∧ 0<a.step ∧ True
private def resume20 (a : Page) (code i j n h p q : ℕ) :=
  cached a code i j n (h-(a.cut+1)) p q
private def tMf (a : Page) (code i j n : ℕ) :=
  let v := data20 a i j 0
  force v.1 fun d => force v.2 fun t =>
  if Nat.blt d 2130706433 then
    force (Nat.mul d t) fun k =>
    force (a.cut+1+limit a i j) fun w =>
    force (a.cut+1) fun h =>
    lead20 a.M d t k a.step w (resume20 a code i j) n h 0 0
  else cached a code i j n 0 0 0
set_option maxHeartbeats 13500 in
private theorem resume20_eq (a : Page) (code : ℕ) (h : sane20 a) (i j n m p q aE7 : ℕ) :
    ∃ z, 0<z ∧ a.scan i j n m z aE7 = resume20 a code i j n (a.cut+m+1) p q := by
  rw [resume20,show a.cut + m + 1 - (a.cut + 1) = m by omega,cached_eq a code h.2.1]
  exact walk20_eq a code h.1 i j n m p q aE7
set_option maxHeartbeats 8000 in
private theorem append20 (a : Page) (ha : sane20 a) (i j n m aE7 x R : ℕ)
    (h : m+a.step ≤ limit a i j) (hx : x < 1024)
    (hp : (page a.M).kgt (data20 a i j 0).1 (data20 a i j 0).2 (a.cut+m+1) (1024-x) = true)
    (ht : ∃ t, 0<t ∧ a.scan i j n (m+a.step) t (1024-x) = R) :
    ∃ z, 0<z ∧ a.scan i j (n+1) m z aE7 =
      a.step*((data20 a i j 0).1*(data20 a i j 0).2*(1024-x)*(1024-x) +
        ((data20 a i j 0).2+1)*1024^2) + R := by
  unfold limit at h
  split at h
  · next hy =>
    have hj := bound_cut (le_min_iff.mp h).1
    have _d20heg := data_early a i j _ hy.2 (le_trans (min_le_right (edge20 a i-j) _) hj)
    obtain ⟨t,ht,ht'⟩ := ht
    obtain ⟨z,hz,hz',hz''⟩ := link (Nat.sub_le 1024 x) ht aE7
    refine ⟨z, Nat.zero_lt_one.trans hz,?_⟩
    rw [scan,if_neg hz.ne',hz',hz'',ht']
    dsimp only
    unfold edge20 at _d20heg
    rw [←fee20_eq a ha.1 i j m _ x]
    simp only [fee20,charge20_eq,_d20heg]
    rw [angle,if_pos hp,if_neg (Nat.sub_pos_of_lt hx).ne']
  · have := ha.2.1
    omega
set_option maxHeartbeats 6500 in
private theorem lead20_ok (M D T C S B : ℕ) (adu : ℕ → ℕ → ℕ → ℕ → ℕ)
    (amg : ℕ → ℕ → ℕ → ℕ → Prop) (hd : D < 2130706433)
    (hz : ∀ m prev, amg 0 m prev 1000000000000000000000000000000000000000000)
    (hr : ∀ n m p q prev, amg n m prev (adu n (C+m+1) p q))
    (hp : ∀ n m prev x R, m+S ≤ B → x < 1024 →
      (page M).kgt D T (C+m+1) (1024-x) = true →
      amg n (m+S) (1024-x) R →
      amg (n+1) m prev (S*(D*T*(1024-x)*(1024-x)+(T+1)*1024^2) + R))
    (n m p q prev : ℕ) :
    amg n m prev (lead20 M D T (D*T) S (C+1+B) adu n (C+m+1) p q) := by
  induction n generalizing m p q prev with
  | zero => exact hz m prev
  | succ n ih =>
    rw [lead20,nTf]
    split
    · next hc =>
      rw [Nat.ble_eq] at hc
      have lt : m+S ≤ B := by omega
      split
      · exact hr (n+1) m p q prev
      · next x hg =>
        obtain ⟨hx,hx'⟩ := quick20_valid hd hg
        have ht := ih (m+S) q x (1024-x)
        rw [show C+(m+S)+1=C+m+1+S by omega] at ht
        exact hp n m prev x _ lt hx hx' ht
    · exact hr (n+1) m p q prev
set_option maxHeartbeats 8000 in
private theorem lead20_eq (a : Page) (code : ℕ) (ha : sane20 a) (i j n m p q aE7 : ℕ)
    (hd : (data20 a i j 0).1<2130706433) :
    ∃ z, 0<z ∧ a.scan i j n m z aE7 =
      lead20 a.M (data20 a i j 0).1 (data20 a i j 0).2
        ((data20 a i j 0).1*(data20 a i j 0).2)
        a.step (a.cut+1+limit a i j) (resume20 a code i j) n (a.cut+m+1) p q :=
  lead20_ok a.M (data20 a i j 0).1 (data20 a i j 0).2 a.cut a.step
    (limit a i j) (resume20 a code i j)
    (fun n m prev R => ∃ z, 0<z ∧ a.scan i j n m z prev = R) hd
    (fun _ _ => ⟨1,by decide,rfl⟩) (resume20_eq a code ha i j)
    (append20 a ha i j) n m p q aE7
set_option maxHeartbeats 13500 in
private theorem start20_eq (a : Page) (code : ℕ) (ha : sane20 a) (i j n : ℕ) :
    ∃ z, 0<z ∧ a.scan i j n 0 z 0 = tMf a code i j n := by
  simp only [tMf,nTf]
  split
  · next hd => exact lead20_eq a code ha i j n 0 0 0 0 (Nat.blt_eq.mp hd)
  · rw [cached_eq a code ha.2.1]
    exact walk20_eq a code ha.1 i j n 0 0 0 0
private def line20 (a : Page) (code : ℕ) (i : ℕ) : ℕ → ℕ → ℕ
  | 0,j => if edge20 a i < j then 0 else aPM
  | n+1,j =>
    let x := tMf a code i j 144
    let nx := min a.di (a.stop-i)
    let ny := min a.dj (edge20 a i+1-j)
    Nat.add (Nat.mul (Nat.mul x nx) ny) (force (j+a.dj) fun j => line20 a code i n j)
private theorem line20_bound (a : Page) (code : ℕ) (h : sane20 a) (i n j : ℕ) :
    ∃ ws, a.row i j ws ≤ line20 a code i n j := by
  induction n generalizing j with
  | zero => exact ⟨[],le_rfl⟩
  | succ n ih =>
    obtain ⟨xs,hxs⟩ := ih (j+a.dj)
    obtain ⟨z,_,hz⟩ := start20_eq a code h i j 144
    refine ⟨z::xs,?_⟩
    rw [row]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz.le)) hxs
def ledger20 (a : Page) (code : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,i => Nat.add (line20 a code i (edge20 a i/a.dj+1) 0)
     (force (i+a.di) fun i => ledger20 a code n i)
private theorem ledger20_bound (a : Page) (code : ℕ) (h : sane20 a) (n i : ℕ) :
    ∃ ws : List (List ℕ), ws.length=n ∧ a.rows i ws ≤ ledger20 a code n i := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨ws,hw,hq⟩ := ih (i+a.di)
    obtain ⟨ts,ht⟩ := line20_bound a code h i (edge20 a i/a.dj+1) 0
    exact ⟨ts::ws,by simp only [List.length_cons,hw],Nat.add_le_add ht hq⟩
end ahk.Geo.ahm.ahl.Page.Fit20
namespace ahk.Geo.ahm.ahl
theorem Page.d06.fit20 {a : Page} {i j v : ℕ} (code n : ℕ)
    (h : Page.Fit20.sane20 a ∧ Page.Fit20.ledger20 a code n i ≤ v ∧ v < Page.aPM ∧
      i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*n) : Page.d06 a i j v := by
  obtain ⟨ha,hv,hv',hi,hj,hn⟩ := h
  obtain ⟨w,hw,ht⟩ := Page.Fit20.ledger20_bound a code ha n i
  exact Page.d06.gather w ⟨ht.trans hv,hv',ha.2.1,hi,hj,hw.symm ▸ hn⟩
end ahk.Geo.ahm.ahl
namespace ahk.Geo.ahm.dRh.Page.Fit20
open ahk.nTd ahk.Geo.ahm.ahl.vgh ahk.Geo.ahm.GridFitter20
private theorem link {l y : ℕ} (hl : l≤1024) (hy : 0<y) (aE7 : ℕ) :
    ∃ z, 1<z ∧ z%2048=l ∧ Page.advance z aE7=y := by
  by_cases hp : aE7=0
  · refine ⟨l+2048*y,by omega,by omega,?_⟩
    unfold Page.advance
    rw [show (l+2048*y)/2048=y by omega]
    simp [hp] <;> omega
  · refine ⟨l+2048*(32*y+31),by omega,by omega,?_⟩
    unfold Page.advance
    rw [show (l+2048*(32*y+31))/2048=32*y+31 by omega]
    simp only [hp,if_false]
    split_ifs <;> omega
def edge20 (a : Page) (i : ℕ) := min (a.D-6*i) ((a.W-i)/2)
def data20 (a : Page) (i j d : ℕ) : ℕ × ℕ :=
  let x := a.D-6*i-j
  let y := a.W-i-2*j
  let g := min (y+(d-j)) (x+2*d)
  (x+5*g,a.B+a.hi*(g-i)-a.lo*(i-g))
private def fee20 (a : Page) (i j m d x : ℕ) :=
  let t := data20 a i j d
  hHP a.M t.1 t.2 (a.cut+m+1) x
private theorem fee20_eq (a : Page) (ht : a.top=1336) (i j m d x : ℕ) :
    fee20 a i j m d x = a.anp i j m d (1024-x) := by
  have hp : a.kgt = (page a.M).kgt := by
    funext D T u l
    simp only [kgt,page,ht] <;> rfl
  simp only [fee20,charge20_eq,anp,hp]
  rfl
private def ubO (a : Page) (i j m : ℕ) :=
  let r := data20 a i j (edge20 a i-j)
  gate (r.1*r.2) a.M (a.cut+m+1) r.2
private def tauGuide (a : Page) :=
  if a.τ = 46683 then 2354 else if a.τ = 46699 then 46677 else if a.τ = 48359 then 48322 else a.τ
private def denGuide (a : Page) :=
  if a.τ = 46683 then 153 else if a.τ = 46699 then 3129 else if a.τ = 48359 then 2751 else a.c
private def fzT (a : Page) (code t : ℕ) :=
  if a.τ = 46683 then
    max ((a.τ*t-1)/a.c) ((2354*(t-code%16)-1)/153)
  else (tauGuide a*t-1)/denGuide a
private def nextAngle (a : Page) (code : ℕ) (i j m n p q : ℕ) :=
  let d := min (edge20 a i-j) (fzT a code (m+a.step))
  let r := data20 a i j d
  let x := choose20 a.M r.1 r.2 (a.cut+m+1) n p q
  if 0 < i+j then x else x-(((code/16) >>> (7*(143-n)))%128)
private def walk20 (a : Page) (code : ℕ) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => aPM
  | n+1,m,p,q =>
    if ubO a i j m then fee20 a i j m (edge20 a i-j) 1024 else
      let d := min (edge20 a i-j) ((a.τ*(m+a.step)-1)/a.c)
      force (nextAngle a code i j m n p q) fun x =>
      Nat.add (Nat.mul a.step (fee20 a i j m d x))
        (force (Nat.add m a.step) fun t => walk20 a code i j n t q x)
private theorem walk20_eq (a : Page) (code : ℕ) (ht : a.top=1336) (i j n m p q aE7 : ℕ) :
    ∃ z, 0<z ∧ a.scan i j n m z aE7 = walk20 a code i j n m p q := by
  induction n generalizing m p q aE7 with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    simp only [walk20,nTf,fee20_eq a ht]
    split
    · refine ⟨1,by decide,?_⟩
      rw [scan,if_pos rfl]
      rfl
    · let x := nextAngle a code i j m n p q
      obtain ⟨t,ht,ht'⟩ := ih (m+a.step) q x (1024-x)
      obtain ⟨z,hz,hz',hz''⟩ := link (show 1024-x≤1024 by omega) ht aE7
      refine ⟨z,by omega,?_⟩
      rw [scan,if_neg (by omega : z≠1),hz',hz'',ht']
      rfl
/- If δ ≤ j and the first horizontal capacity exceeds the second,
   the two branches of the geometry coincide at the latter capacity.
   Use this exact identity over the initial segment. -/
private def limit (a : Page) (i j : ℕ) :=
  if 0 < i+j ∧ a.W-i-2*j ≤ a.D-6*i-j then
    min ((j+1)*a.c/a.τ) ((j+1)*denGuide a/tauGuide a)
  else 0
private theorem bound_cut {j c t x : ℕ} (h : x ≤ (j+1)*c/t) :
    (t*x-1)/c ≤ j := by
  by_cases hc : c=0
  · subst c; simp
  have hx : t*x ≤ (j+1)*c := by
    by_cases ht : t=0
    · subst t; simp
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0<t)).mp h
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<c)).mpr
  have hp := Nat.mul_pos (show 0<j+1 by omega) (show 0<c by omega)
  change t*x-1 < (j+1)*c
  omega
private theorem data_early (a : Page) (i j d : ℕ)
    (h : a.W-i-2*j ≤ a.D-6*i-j) (hd : d ≤ j) :
    data20 a i j d = data20 a i j 0 := by
  simp only [data20,Nat.sub_eq_zero_of_le hd,Nat.zero_sub,Nat.add_zero,Nat.mul_zero]
  rw [min_eq_left (by omega : a.W-i-2*j ≤ a.D-6*i-j+2*d),min_eq_left h]
private def current (a : Page) (code : ℕ) (i j U V W xx yy zz : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => aPM
  | n+1,m,p,q =>
    force (Nat.add (Nat.add a.cut m) 1) fun h =>
    if gate W a.M h V then hHP a.M U V h 1024 else
    force (Nat.add m a.step) fun t =>
    if Nat.ble t zz then
      force (choose20 a.M xx yy h n p q) fun x =>
        Nat.add (Nat.mul a.step (hHP a.M xx yy h x)) (current a code i j U V W xx yy zz n t q x)
    else
      let d := min (edge20 a i-j) ((a.τ*t-1)/a.c)
      force (nextAngle a code i j m n p q) fun x =>
        Nat.add (Nat.mul a.step (fee20 a i j m d x)) (current a code i j U V W xx yy zz n t q x)
private def cached (a : Page) (code : ℕ) (i j n m p q : ℕ) :=
  let tail := data20 a i j (edge20 a i-j)
  let base := data20 a i j 0
  force tail.1 fun u => force tail.2 fun v => force (Nat.mul u v) fun w =>
  force base.1 fun x => force base.2 fun y => force (limit a i j) fun z =>
  current a code i j u v w x y z n m p q
set_option maxHeartbeats 70000 in
private theorem cached_eq (a : Page) (code : ℕ) (hs : 0<a.step) (i j n m p q : ℕ) :
    cached a code i j n m p q = walk20 a code i j n m p q := by
  unfold cached
  simp only [nTf]
  induction n generalizing m p q with
  | zero => rfl
  | succ n ih =>
    simp only [current,walk20,nTf,ih]
    by_cases h : Nat.ble (Nat.add m a.step) (limit a i j) = true
    · rw [if_pos h]
      rw [Nat.ble_eq] at h
      change m+a.step ≤ limit a i j at h
      unfold limit at h
      split at h
      · next hu =>
        rw [le_min_iff] at h
        have hd := data_early a i j _ hu.2 (le_trans (min_le_right (edge20 a i-j) _) (bound_cut h.1))
        have hg : fzT a code (m+a.step) ≤ j := by
          unfold fzT
          split
          · next ht =>
            rw [max_le_iff]
            refine ⟨bound_cut h.1, bound_cut ?_⟩
            have hl := h.2
            simp [denGuide,tauGuide,ht] at hl
            exact le_trans (Nat.sub_le _ _) hl
          · exact bound_cut h.2
        have hd' := data_early a i j _ hu.2 (le_trans (min_le_right (edge20 a i-j) _) hg)
        simp only [fee20,nextAngle,hd,hd',hu.1,if_true]
        rfl
      · change m+a.step ≤ 0 at h
        omega
    · rw [if_neg h]
      rfl
abbrev sane20 (a : Page) := a.top=1336 ∧ 0<a.step ∧ True
private def resume20 (a : Page) (code i j n h p q : ℕ) :=
  cached a code i j n (h-(a.cut+1)) p q
private def tMf (a : Page) (code i j n : ℕ) :=
  let v := data20 a i j 0
  force v.1 fun d => force v.2 fun t =>
  if Nat.blt d 2130706433 then
    force (Nat.mul d t) fun k =>
    force (a.cut+1+limit a i j) fun w =>
    force (a.cut+1) fun h =>
    lead20 a.M d t k a.step w (resume20 a code i j) n h 0 0
  else cached a code i j n 0 0 0
set_option maxHeartbeats 13500 in
private theorem resume20_eq (a : Page) (code : ℕ) (h : sane20 a) (i j n m p q aE7 : ℕ) :
    ∃ z, 0<z ∧ a.scan i j n m z aE7 = resume20 a code i j n (a.cut+m+1) p q := by
  rw [resume20,show a.cut + m + 1 - (a.cut + 1) = m by omega,cached_eq a code h.2.1]
  exact walk20_eq a code h.1 i j n m p q aE7
set_option maxHeartbeats 8000 in
private theorem append20 (a : Page) (ha : sane20 a) (i j n m aE7 x R : ℕ)
    (h : m+a.step ≤ limit a i j) (hx : x < 1024)
    (hp : (page a.M).kgt (data20 a i j 0).1 (data20 a i j 0).2 (a.cut+m+1) (1024-x) = true)
    (ht : ∃ t, 0<t ∧ a.scan i j n (m+a.step) t (1024-x) = R) :
    ∃ z, 0<z ∧ a.scan i j (n+1) m z aE7 =
      a.step*((data20 a i j 0).1*(data20 a i j 0).2*(1024-x)*(1024-x) +
        ((data20 a i j 0).2+1)*1024^2) + R := by
  unfold limit at h
  split at h
  · next hy =>
    have hj := bound_cut (le_min_iff.mp h).1
    have _d20heg := data_early a i j _ hy.2 (le_trans (min_le_right (edge20 a i-j) _) hj)
    obtain ⟨t,ht,ht'⟩ := ht
    obtain ⟨z,hz,hz',hz''⟩ := link (Nat.sub_le 1024 x) ht aE7
    refine ⟨z, Nat.zero_lt_one.trans hz,?_⟩
    rw [scan,if_neg hz.ne',hz',hz'',ht']
    dsimp only
    unfold edge20 at _d20heg
    rw [←fee20_eq a ha.1 i j m _ x]
    simp only [fee20,charge20_eq,_d20heg]
    rw [angle,if_pos hp,if_neg (Nat.sub_pos_of_lt hx).ne']
  · have := ha.2.1
    omega
set_option maxHeartbeats 6500 in
private theorem lead20_ok (M D T C S B : ℕ) (adu : ℕ → ℕ → ℕ → ℕ → ℕ)
    (amg : ℕ → ℕ → ℕ → ℕ → Prop) (hd : D < 2130706433)
    (hz : ∀ m prev, amg 0 m prev 1000000000000000000000000000000000000000000)
    (hr : ∀ n m p q prev, amg n m prev (adu n (C+m+1) p q))
    (hp : ∀ n m prev x R, m+S ≤ B → x < 1024 →
      (page M).kgt D T (C+m+1) (1024-x) = true →
      amg n (m+S) (1024-x) R →
      amg (n+1) m prev (S*(D*T*(1024-x)*(1024-x)+(T+1)*1024^2) + R))
    (n m p q prev : ℕ) :
    amg n m prev (lead20 M D T (D*T) S (C+1+B) adu n (C+m+1) p q) := by
  induction n generalizing m p q prev with
  | zero => exact hz m prev
  | succ n ih =>
    rw [lead20,nTf]
    split
    · next hc =>
      rw [Nat.ble_eq] at hc
      have lt : m+S ≤ B := by omega
      split
      · exact hr (n+1) m p q prev
      · next x hg =>
        obtain ⟨hx,hx'⟩ := quick20_valid hd hg
        have ht := ih (m+S) q x (1024-x)
        rw [show C+(m+S)+1=C+m+1+S by omega] at ht
        exact hp n m prev x _ lt hx hx' ht
    · exact hr (n+1) m p q prev
set_option maxHeartbeats 8000 in
private theorem lead20_eq (a : Page) (code : ℕ) (ha : sane20 a) (i j n m p q aE7 : ℕ)
    (hd : (data20 a i j 0).1<2130706433) :
    ∃ z, 0<z ∧ a.scan i j n m z aE7 =
      lead20 a.M (data20 a i j 0).1 (data20 a i j 0).2
        ((data20 a i j 0).1*(data20 a i j 0).2)
        a.step (a.cut+1+limit a i j) (resume20 a code i j) n (a.cut+m+1) p q :=
  lead20_ok a.M (data20 a i j 0).1 (data20 a i j 0).2 a.cut a.step
    (limit a i j) (resume20 a code i j)
    (fun n m prev R => ∃ z, 0<z ∧ a.scan i j n m z prev = R) hd
    (fun _ _ => ⟨1,by decide,rfl⟩) (resume20_eq a code ha i j)
    (append20 a ha i j) n m p q aE7
set_option maxHeartbeats 13500 in
private theorem start20_eq (a : Page) (code : ℕ) (ha : sane20 a) (i j n : ℕ) :
    ∃ z, 0<z ∧ a.scan i j n 0 z 0 = tMf a code i j n := by
  simp only [tMf,nTf]
  split
  · next hd => exact lead20_eq a code ha i j n 0 0 0 0 (Nat.blt_eq.mp hd)
  · rw [cached_eq a code ha.2.1]
    exact walk20_eq a code ha.1 i j n 0 0 0 0
private def line20 (a : Page) (code : ℕ) (i : ℕ) : ℕ → ℕ → ℕ
  | 0,j => if edge20 a i < j then 0 else aPM
  | n+1,j =>
    let x := tMf a code i j 144
    let nx := min a.di (a.stop-i)
    let ny := min a.dj (edge20 a i+1-j)
    Nat.add (Nat.mul (Nat.mul x nx) ny) (force (j+a.dj) fun j => line20 a code i n j)
private theorem line20_bound (a : Page) (code : ℕ) (h : sane20 a) (i n j : ℕ) :
    ∃ ws, a.row i j ws ≤ line20 a code i n j := by
  induction n generalizing j with
  | zero => exact ⟨[],le_rfl⟩
  | succ n ih =>
    obtain ⟨xs,hxs⟩ := ih (j+a.dj)
    obtain ⟨z,_,hz⟩ := start20_eq a code h i j 144
    refine ⟨z::xs,?_⟩
    rw [row]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz.le)) hxs
def ledger20 (a : Page) (code : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,i => Nat.add (line20 a code i (edge20 a i/a.dj+1) 0)
     (force (i+a.di) fun i => ledger20 a code n i)
private theorem ledger20_bound (a : Page) (code : ℕ) (h : sane20 a) (n i : ℕ) :
    ∃ ws : List (List ℕ), ws.length=n ∧ a.rows i ws ≤ ledger20 a code n i := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨ws,hw,hq⟩ := ih (i+a.di)
    obtain ⟨ts,ht⟩ := line20_bound a code h i (edge20 a i/a.dj+1) 0
    exact ⟨ts::ws,by simp only [List.length_cons,hw],Nat.add_le_add ht hq⟩
end ahk.Geo.ahm.dRh.Page.Fit20
namespace ahk.Geo.ahm.dRh
theorem Page.d06.fit20 {a : Page} {i j v : ℕ} (code n : ℕ)
    (h : Page.Fit20.sane20 a ∧ Page.Fit20.ledger20 a code n i ≤ v ∧ v < Page.aPM ∧
      i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*n) : Page.d06 a i j v := by
  obtain ⟨ha,hv,hv',hi,hj,hn⟩ := h
  obtain ⟨w,hw,ht⟩ := Page.Fit20.ledger20_bound a code ha n i
  exact Page.d06.gather w ⟨ht.trans hv,hv',ha.2.1,hi,hj,hw.symm ▸ hn⟩
end ahk.Geo.ahm.dRh
