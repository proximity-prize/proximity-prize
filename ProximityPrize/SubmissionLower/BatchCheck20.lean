import ProximityPrize.SubmissionLower.SharedCards20
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
namespace ahk.Certificate.a9e.a9c.aAy.bpE.Fast20
open ahk.Dual ahk.aeH ahk.Certificate.aOL.bpD
open ahk.Certificate.Interval ahk.Certificate.Data
/- Normalize indices before looking up a row, including repeated endpoints. -/
private def key {α : Type} (f : ℕ → α) (i : ℕ) : α :=
  Nat.casesOn (motive := fun _ => α) i (f 0) (fun j => f (Nat.succ j))
private theorem key_eq {α : Type} (f : ℕ → α) : key f = f := by
  funext i
  cases i <;> rfl
/- When z lies at or before the first ray, the interpolation is constant. -/
private def quote (c : Card) (C : nfu) (z w : ℕ) : Bool :=
  let r := c.ate false
  cond (Nat.ble z r.z)
    (Nat.ble z (c.ate true).z && C.check S w r.a r.T)
    (c.charge C z w)
private theorem aiE (c : Card) (C : nfu) (z w : ℕ) :
    quote c C z w = c.charge C z w := by
  simp only [quote, Bool.cond_eq_if,Nat.ble_eq]
  split
  next h =>
    have hd : 0 < max 1 ((c.ate true).z-(c.ate false).z) := by omega
    apply Bool.eq_iff_iff.mpr
    simp only [Card.charge,aas,Nat.sub_eq_zero_of_le h,Nat.sub_zero,zero_mul,
      add_zero,Nat.mul_div_cancel_left _ hd,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq]
  next => rfl
def m2j (n : ℕ) (f : ℕ → Card) (C : nfu) (z w i : ℕ) : Bool :=
  cond (Nat.blt i n) (quote (key f i) C z w) false
theorem supports_eq (n : ℕ) (f : ℕ → Card) (C : nfu) (z w i : ℕ) :
    m2j n f C z w i = nft.m2j ((List.range n).map f) C z w i := by
  unfold m2j nft.m2j
  simp only [key_eq, aiE,Bool.cond_eq_if, Nat.blt_eq]
  by_cases h : i<n
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_map, List.getElem_range,
      if_pos h]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h), if_neg h]
private def mirror (a b : Ray) (x y : aOL.bpD.aj0)
    (f : aOL.bpD.aj0 → Ray → Bool) : Bool :=
  cond (Nat.beq a.z b.z && Nat.beq a.a b.a && Nat.beq a.T b.T &&
        Nat.beq x.cut y.cut && Nat.beq x.u y.u && Nat.beq x.D y.D && Nat.beq x.c y.c)
    (f x a) (f x a && f y b)
private theorem mirror_eq (a b : Ray) (x y : aOL.bpD.aj0)
    (f : aOL.bpD.aj0 → Ray → Bool) :
    mirror a b x y f = (f x a && f y b) := by
  cases a; cases b; cases x; cases y
  simp only [mirror,Bool.cond_eq_if,Bool.and_eq_true,Nat.beq_eq]
  split
  next h =>
    obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
    exact (Bool.and_self _).symm
  next => rfl
private theorem diag (q : aOL.bpD.aj0) (r : Ray) (R P : ℕ → ℕ) (l : ℕ) :
    q.aav r R P l l = 0 := by
  simp only [aj0.aav,min_eq_left (le_max_left _ _),diff,Nat.sub_self,nyR,skJ,
    show ∀ a b, Nat.sub a b = a-b from fun a b => rfl,
    show ∀ a b, Nat.mul a b = a*b from fun a b => rfl,
    show ∀ a b, Nat.add a b = a+b from fun a b => rfl,
    zero_mul,mul_zero,zero_add,add_zero]
  decide
/- Empty tapes with coincident left breakpoints need only the middle bill.
   Every other card keeps the original admission test. -/
private def simple (c : Card) (O : khO) (m : Env) (M : ℕ) (R P A : ℕ → ℕ) : Bool :=
  cond (Nat.beq c.o 0 && Nat.beq c.l 0 && Nat.beq c.h 0 && Nat.beq c.f N && c.mUD.isEmpty)
    (Nat.ble c.e N && Nat.beq (c.skN false).mgU (c.skN true).mgU &&
      mirror (c.ate false) (c.ate true) (c.skN false) (c.skN true) fun q r =>
        q.dLS (m.d+1) r P &&
        Nat.blt (Nat.add (q.aav r R P 0 c.e) (diff A c.e N)) (Nat.mul N M))
    (c.nfw O m M R P A)
private theorem jYD (c : Card) (O : khO) (m : Env) (M : ℕ) (R P A : ℕ → ℕ) :
    simple c O m M R P A = c.nfw O m M R P A := by
  simp only [simple,mirror_eq,Bool.cond_eq_if,Bool.and_eq_true,Nat.beq_eq,List.isEmpty_iff]
  split
  next hg =>
    obtain ⟨⟨⟨⟨ho,hl⟩,hh⟩,hf⟩,ht⟩ := hg
    apply Bool.eq_iff_iff.mpr
    simp only [Card.nfw,ho,hl,hh,hf,ht,if_true,Card.cert,Card.gfZ,
      kBz,hJO,diag,show diff A 0 0 = 0 from Nat.sub_self _,
      Bool.and_eq_true,decide_eq_true_eq, Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,
      show ∀ a b, Nat.mul a b = a*b from fun a b => rfl,
      show ∀ a b, Nat.add a b = a+b from fun a b => rfl,Nat.zero_le,
      Nat.le_refl,zero_add,add_zero,or_true,true_and,and_true,mul_assoc,Nat.mul_lt_mul_left (by decide : 0<2)]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.1,h.2.2.1⟩, h.2.1.2,h.2.2.2⟩,fun h => ⟨h.1.1,⟨h.1.2.1,h.2.1⟩,h.1.2.2,h.2.2⟩⟩
  next => rfl
def entryFast (n : ℕ) (f : ℕ → Card) (tick : ℕ → ℕ) (O : khO) (i : Bin)
    (M d : ℕ) (u : Span → ℕ) (factor : ℕ) (C : nfu) (R P xx : ℕ → ℕ) (p : avX) :=
  hJ8 n (fun j => simple (f j) O (config i d) M (key R) (key P) (key (idt i xx))) &&
  hJ8 (p.n+1) fun j =>
    cond (Nat.blt (u (p.row j)) (Nat.mul factor (p.row j).C))
      (m2j n f C (Nat.add (p.tick j) 1) (u (p.row j)) (tick j)) true
theorem aNv {n : ℕ} {f : ℕ → Card} {tick time : ℕ → ℕ} {O : khO} {i : Bin}
    {M d : ℕ} {u : Span → ℕ} {factor : ℕ} {C : nfu} {R P xx : ℕ → ℕ} {p : avX}
    (h : entryFast n f tick O i M d u factor C R P xx p = true) :
    nfv.nfz ⟨(List.range n).map f,tick,time⟩ O i M d u factor C R P xx p = true := by
  simp only [entryFast,jYD,key_eq,Bool.cond_eq_if,Nat.blt_eq,nfv.nfz,nft.nfC,supports_eq,Bool.and_eq_true] at h ⊢
  exact ⟨List.all_eq_true.mpr (by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact hJ9.mp h.1 i (List.mem_range.mp hi)),h.2⟩
/- Primitive arithmetic for the outer invoice. All slots, including zero-width
   ones, retain the original test and charge. -/
private def coarseA (S s v k : ℕ) (R : ℕ → ℕ) (l r t q : ℕ) : Bool :=
  let w (i : ℕ) := Nat.sub (R (Nat.add i 1)) (R i)
  let ss := Nat.mul S S
  let a := Nat.add (Nat.mul k ss) (Nat.mul v ss)
  let b := fun x => Nat.add (Nat.mul s ss) (Nat.mul k (Nat.mul x x))
  cond (Nat.beq t 0) true (cond (Nat.ble t 2) (Nat.ble a (b (w l)))
    (Nat.blt 0 q && Nat.ble (b (w (Nat.sub r 1))) a))
private def coarseB (S z₀ s v T k : ℕ) (P A U V : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
  let m := Nat.sub r l
  cond (Nat.beq t 0) (Nat.sub (A r) (A l)) <|
  cond (Nat.ble t 2)
    (cond (Nat.beq t 1) (skJ S (Nat.add z₀ v) T (Nat.sub (P r) (P l)) l r)
      (Nat.mul m (Nat.add z₀ s))) <|
  let u := Nat.sub (U r) (U l)
  let w := Nat.sub (V r) (V l)
  let ss := Nat.mul S S
  let x := Nat.mul (Nat.mul (Nat.mul 2 q) S)
    (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 z₀) v) m) S) (Nat.mul k u))
  let y := Nat.mul (Nat.mul m (Nat.add (Nat.mul v v) (Nat.mul q q))) ss
  let z := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 v) k) S) u
  let b := Nat.mul (Nat.mul k k) w
  let c := Nat.mul (Nat.mul (Nat.mul 4 k) s) (Nat.sub (Nat.mul S u) w)
  let a := Nat.add (Nat.add (Nat.add (Nat.add x y) z) b) c
  let d := Nat.mul (Nat.mul 4 q) ss
  Nat.div (Nat.sub (Nat.add a d) 1) d
private theorem coarseA_eq : coarseA = skE := by
  funext S s v k R l r t q
  apply Bool.eq_iff_iff.mpr
  simp only [coarseA,skE,sly,slu,Bool.cond_eq_if,Nat.beq_eq,Nat.ble_eq,
    Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq,pow_two]
  split_ifs <;> simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq] <;> rfl
private theorem coarseB_eq : coarseB = skD := by
  funext S z₀ s v T k P A U V l r t q
  simp only [coarseB,skD,sls,uv4,af6,pow_two,
    Bool.cond_eq_if,Nat.beq_eq,Nat.ble_eq]
  rfl
private def edge (p i : ℕ) :=
  let t := Blocks.extra p
  let j := Nat.sub i t
  cond (Nat.beq i 0) 0 <|
  cond (Nat.ble i t) (Blocks.pivot 0 (field 180 14 p) i 16) <|
  cond (Nat.ble j 9) (Blocks.pivot (field 28 14 p) (field 42 14 p) (Nat.sub j 1) 8) <|
  cond (Nat.beq j 10) (field 56 14 p) <|
  cond (Nat.blt j 13) (field (Nat.add 142 (Nat.mul 14 (Nat.sub j 11))) 14 p) 8192
private def kind (p i : ℕ) :=
  let j := Nat.sub i (Blocks.extra p)
  cond (Nat.blt i (Blocks.extra p)) 3 <|
  cond (Nat.beq j 0 || Nat.beq j 9) 0 <|
  cond (Nat.blt j 9) 3 (field (Nat.add 170 (Nat.mul 2 (Nat.sub j 10))) 2 p)
private def fee (p i : ℕ) :=
  let t := Blocks.extra p
  Nat.mul 100000 (cond (Nat.blt i t) (field (Nat.add 194 (Nat.mul 9 i)) 9 p)
    (field (Nat.add 70 (Nat.mul 9 (Nat.sub (Nat.sub i t) 1))) 9 p))
private theorem hMm : edge = Blocks.edge := by
  funext p i
  simp only [edge,Blocks.edge,Bool.cond_eq_if,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq]
  rfl
private theorem kind_eq : kind = Blocks.kind := by
  funext p i
  simp only [kind,Blocks.kind,Bool.cond_eq_if,Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq]
  rfl
private theorem ae4 : fee = Blocks.fee := by
  funext p i
  simp only [fee,Blocks.fee,Bool.cond_eq_if,Nat.blt_eq]
  rfl
private def ticket (n m p : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  Nat.beq (edge p (Blocks.size p)) n &&
  hJ8 (Blocks.size p) (fun i =>
    let l := edge p i
    let r := edge p (Nat.add i 1)
    Nat.beq l r || (Nat.blt l r && Nat.ble r n && test l r (kind p i) (fee p i))) &&
  Nat.blt (bbK (Blocks.size p)
    (fun i => cost (edge p i) (edge p (Nat.add i 1)) (kind p i) (fee p i))) (Nat.mul n m)
private theorem r5w : ticket = Blocks.lKq := by
  funext n m p test cost
  apply Bool.eq_iff_iff.mpr
  simp only [ticket,Blocks.lKq,hMm,kind_eq,ae4,Bool.and_eq_true,hJ9,
    Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,decide_eq_true_eq]
  rfl
private def unitCard (C : nfu) (s M z w p : ℕ) (R P A U V : ℕ → ℕ) :=
  let T := field 0 28 p
  let k := up (T*T) (s-(z-T₀))
  rqY C S T₀ s w z T k &&
  ticket N M p (coarseA S s (z-T₀) k R) (coarseB S T₀ s (z-T₀) T k P A U V)
private theorem unitCard_eq : unitCard = nh7 := by
  funext C s M z w p R P A U V
  simp only [unitCard,nh7,Blocks.aCQ,r5w,coarseA_eq,coarseB_eq]
open kSa
variable [aMV : bpB]
private def out (a : aCO) (i : Bin) (xx : ℕ → ℕ) :=
  hJ8 a.n fun j =>
    unitCard dg i.gap 11168834 (a.z j) (a.w j) (a.token j) r4 p4 (key (idt i xx)) u4 v4
theorem outer {a : aCO} {i : Bin} {xx : ℕ → ℕ}
    (h : out a i xx = true) : a.kR3 i xx = true := by
  simpa only [out,unitCard_eq,key_eq,aCO.kR3] using h
open ahk.hJz
/- The cubic tile check and its accumulated clock price use the original
   coefficients and truncations. -/
private def endC (a A B C D : ℕ) :=
  (Nat.add A (Nat.mul a (Nat.add B (Nat.mul a (Nat.add C (Nat.mul a D))))))
private def midC (a b A B C D : ℕ) :=
  (Nat.add (Nat.add (Nat.add (Nat.mul 3 A) (Nat.mul (Nat.add (Nat.mul 2 a) b) B)) (Nat.mul (Nat.mul a (Nat.add a (Nat.mul 2 b))) C)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 3 a) a) b) D))
private def afH (p : ahk.hJz.apZ) (l h a b : ℕ) :=
  let x := endC a p.a p.b p.c p.d
  let y := midC a b p.a p.b p.c p.d
  let z := midC b a p.a p.b p.c p.d
  let w := endC b p.a p.b p.c p.d
  let f := endC a p.e p.f p.g p.h
  let g := midC a b p.e p.f p.g p.h
  let j := midC b a p.e p.f p.g p.h
  let k := endC b p.e p.f p.g p.h
  Nat.ble (Nat.mul l x) (Nat.mul 672 f) &&
  (Nat.ble (Nat.add (Nat.mul l y) (Nat.mul h x)) (Nat.mul 672 (Nat.add f g)) &&
  (Nat.ble (Nat.add (Nat.mul l z) (Nat.mul h y)) (Nat.mul 672 (Nat.add g j)) &&
  (Nat.ble (Nat.add (Nat.mul l w) (Nat.mul h z)) (Nat.mul 672 (Nat.add j k)) && Nat.ble (Nat.mul h w) (Nat.mul 672 k))))
private theorem tile_eq : afH = ahk.hJz.apZ.afH := by
  funext p l h a b
  apply Bool.eq_iff_iff.mpr
  simp only [afH,ahk.hJz.apZ.afH,Nat.ble_eq,Bool.and_eq_true,decide_eq_true_eq]
  rfl
private def weight (n a b : ℕ) :=
  let x := (Nat.mul (Nat.mul (Nat.sub n 1) (Nat.sub n 1)) (Nat.mul (Nat.mul a a) a))
  let y := (Nat.mul (Nat.mul (Nat.add n 1) (Nat.add n 1)) (Nat.mul (Nat.mul b b) b))
  let z := (Nat.mul (Nat.mul (Nat.mul (Nat.sub (Nat.mul n n) 1) a) b) (Nat.add a b))
  (Nat.div (Nat.add (Nat.add (Nat.add x y) z) (Nat.sub (Nat.mul 4 n) 1)) (Nat.mul 4 n))
private theorem aFq : weight = hKD := by
  funext n a b
  simp only [weight,hKD,pow_two,pow_succ]
  simp only [pow_zero,one_mul]
  rfl
private def _d20jog (p : ahk.hJz.apZ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, i, _, _ => Nat.ble (Nat.mul i p.a) (Nat.mul 672 p.e)
  | k+1, i, w, z =>
    let j := (Nat.mod w 1024)
    let a := (Nat.mod (Nat.div w 1024) 65536)
    let b := (Nat.mod (Nat.div w 67108864) 65536)
    let t := weight (Nat.sub i j) a b
    (Nat.blt j i && (Nat.ble (Nat.mul a 672) (Nat.mul j 65536) &&
      (Nat.ble (Nat.mul b 672) (Nat.mul i 65536) && Nat.ble t z))) &&
      afH p j i a b && _d20jog p k j (Nat.div w 4398046511104) (Nat.sub z t)
private theorem jog_eq : _d20jog = ahk.hJz.apZ.run := by
  funext p k
  induction k with
  | zero =>
    funext i w z
    apply Bool.eq_iff_iff.mpr
    simp only [_d20jog,ahk.hJz.apZ.run,Nat.ble_eq,decide_eq_true_eq,
      ahk.hJz.apZ.good,zero_mul,add_zero]
    rfl
  | succ k ih =>
    funext i w z
    apply Bool.eq_iff_iff.mpr
    simp only [_d20jog,ahk.hJz.apZ.run,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq,
      tile_eq,aFq,ih,Bool.and_eq_true]
    rfl
private def uZ1 (c : Chart) (i code : ℕ) : Bool :=
  _d20jog c.aqL (Nat.mod (Nat.sub code 2) 16) 672 (Nat.div (Nat.sub code 2) 16) (i*69200*65536^3/(1024*4*103))
private theorem passed_eq : uZ1 = Chart.as3 := by
  funext c i code
  simp only [uZ1,jog_eq,Chart.as3]
  rfl
private def ticker (s δ v : ℕ) (P B : ℕ → ℕ) : Bool :=
  hKi 1024 P && hJ8 1024 fun i =>
    let x := cell P i
    Nat.ble 215000 x &&
      cond (Nat.beq (B i) 0) (hKj s δ v x i)
        (cond (Nat.beq (B i) 1) (Nat.blt 0 i && Nat.ble (cell P (Nat.sub i 1)) x)
           (uZ1 ⟨s,δ,v,x-215000⟩ i (B i)))
private theorem ticker_eq : ticker = hKa := by
  funext s δ v P B
  apply Bool.eq_iff_iff.mpr
  simp only [ticker,passed_eq,hKa,Bool.and_eq_true,hJ9,Nat.ble_eq,decide_eq_true_eq,
    Bool.cond_eq_if,Nat.beq_eq]
  have : ∀ i x, (Nat.blt 0 i && Nat.ble (cell P (Nat.sub i 1)) x) =
      decide (0 < i ∧ cell P (i-1) ≤ x) := by
    intro i x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
    rfl
  simp only [this]
theorem hE4 {m : bpA} {i : Bin}
    (h : (if i.lo = 0 then true else
      ticker i.gap (i.stop-215000) i.lo (key m.gxn) (key (phc i))) = true) :
    m.hE4 i = true := by
  simpa only [bpA.hE4,ticker_eq,key_eq] using h
/- Matching rows can borrow only the invoice at the same clock. The current
   rate and weight are checked independently. An imperfect index hint merely
   falls back to the full invoice. -/
private def pop (z : ℕ) : ℕ :=
  let x := Nat.sub z (Nat.land (Nat.shiftRight z 1) 0x5555555555555555)
  let x := Nat.add (Nat.land x 0x3333333333333333) (Nat.land (Nat.shiftRight x 2) 0x3333333333333333)
  let x := Nat.land (Nat.add x (Nat.shiftRight x 4)) 0x0f0f0f0f0f0f0f0f
  Nat.mod (Nat.shiftRight (Nat.mul x 0x0101010101010101) 56) 256
private def witness (g y j : ℕ) :=
  let w := bpz.anp 72 4722366482869645213696 g (Nat.shiftRight j 6)
  let k := Nat.add (Nat.shiftRight w 64) (pop (Nat.mod w (Nat.shiftLeft 1 (Nat.mod j 64))))
  Nat.mod (Nat.add j (bpz.anp 9 512 y k)) 512
private def resume (g y : ℕ) (a b : aCO) (i : Bin) (xx : ℕ → ℕ) :=
  hJ8 a.n fun j =>
    let z := a.z j
    let p := a.token j
    let T := field 0 28 p
    let k := up (T*T) (i.gap-(z-T₀))
    let l := witness g y j
    rqY dg S T₀ i.gap (a.w j) z T k &&
      ((Nat.blt l b.n && Nat.beq z (b.z l) && Nat.beq p (b.token l)) ||
       ticket N 11168834 p (coarseA S i.gap (z-T₀) k r4)
         (coarseB S T₀ i.gap (z-T₀) T k p4 (key (idt i xx)) u4 v4))
theorem carry (g y : ℕ) {aTa : bpB} {O : khO} {m : bpA} {i : Bin}
    {p : avX} (source : @bpC aTa O m i p) {a : aCO} {xx : ℕ → ℕ}
    (hw : m.gxn = xx) (h : @resume aMV g y a m.outer i xx = true) : @aCO.kR3 aMV a i xx = true := by
  subst xx
  simp only [resume, hJ9, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
    r5w, coarseA_eq, coarseB_eq, key_eq] at h
  refine hJ9.mpr ?_
  intro j hj
  obtain ⟨hr,hb⟩ := h j hj
  rw [nh7]
  rw [Bool.and_eq_true]
  refine ⟨hr,?_⟩
  rcases hb with ⟨⟨hl,hz⟩,hp⟩ | hb
  · have hu := source.outer
    unfold aCO.kR3 at hu
    have hv := hJ9.mp hu _ hl
    rw [nh7] at hv
    rw [hz,hp]
    rw [Bool.and_eq_true] at hv
    exact hv.2
  · exact hb
end ahk.Certificate.a9e.a9c.aAy.bpE.Fast20
