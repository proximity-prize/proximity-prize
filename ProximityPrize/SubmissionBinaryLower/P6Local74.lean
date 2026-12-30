import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubP.Gap74
open Lean (RArray)
open Int.Internal.Linear
structure Channels where
 pos : Nat
 neg : Nat
 rad : Nat
def Channels.read (u : Channels) : Code :=
 ⟨(u.pos:ℤ) - u.neg, Int.ofNat u.rad⟩

def enough (u : Channels) : Bool :=
 Nat.ble (Nat.succ u.neg) u.pos &&
 Nat.ble (Nat.succ (Nat.add u.rad u.pos)) (Nat.add u.neg 1208925819614629174706176)
def Channels.zero : Channels := ⟨0,0,0⟩

def Channels.plus (u v : Channels) : Channels :=
 ⟨Nat.add u.pos v.pos, Nat.add u.neg v.neg, Nat.add u.rad v.rad⟩
def Channels.minus (u v : Channels) : Channels :=
 ⟨Nat.add u.pos v.neg, Nat.add u.neg v.pos, Nat.add u.rad v.rad⟩
def Channels.times (c : Nat) (u : Channels) : Channels :=
 ⟨Nat.mul c u.pos, Nat.mul c u.neg, Nat.mul c u.rad⟩
def Channels.scale : Int → Channels → Channels
 | .ofNat n, u => u.times n
 | .negSucc n, u => (Channels.mk u.neg u.pos u.rad).times (Nat.succ n)
def Channels.constant (x : Int) : Channels :=
 ⟨x.toNat, (Int.neg x).toNat, x.natAbs⟩
def Channels.variableAt (i : Nat) : Channels :=
 ⟨Nat.shiftLeft 1 (Nat.mul 80 (Nat.succ i)), 0, 1⟩
noncomputable def encN : Expr → Channels :=
 Expr.rec (motive := fun _ => Channels) Channels.constant Channels.variableAt
  (fun _ _ x y => x.plus y) (fun _ _ x y => x.minus y) (fun _ x => Channels.scale (-1) x)
  (fun k _ x => Channels.scale k x) (fun _ k x => Channels.scale k x)
noncomputable def rowN : Formula → Channels
 | .le a b => (encN a).minus (encN b)
 | .lt a b => ((encN a).plus (Channels.constant 1)).minus (encN b)
 | _ => Channels.zero
def accu (m : Nat) (x y : Channels) : Channels := (x.times m).plus y
noncomputable def atIndex (g : Store) (i : Nat) : Channels :=
 Nat.casesOn (motive := fun _ => Channels) i (rowN (project false (g 0)))
  (fun j => rowN (project false (g (Nat.succ j))))
noncomputable def pay (g : Store) (d b : Nat) : Nat → Nat → Nat → Channels :=
 Nat.rec (motive := fun _ => Nat → Nat → Channels) (fun _ _ => Channels.zero)
  (fun _ rest pos k =>
   let atRow := Nat.add pos (Nat.mod k (Nat.shiftLeft 1 d))
   let w := Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d
   accu w (atIndex g atRow) (rest (Nat.succ atRow) (Nat.shiftRight k b)))

inductive Tree where
 | s (d b n k : Nat)
 | d (i : Nat) (p q : Tree)
noncomputable def accepts (g : Store) : Tree → Bool
 | .s d b n k => enough (pay g d b n 0 k)
 | .d i p q => accepts (follow g i false) p && accepts (follow g i true) q

noncomputable def fc {α:Type} (x:Nat) (f:Nat→α):α:=Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x
theorem fce {α:Type} (x:Nat) (f:Nat→α):fc x f = f x:=by cases x<;>rfl
noncomputable def rk (f:Formula) (c:Channels→Bool):Bool :=
 Formula.casesOn (motive:=fun _ => Bool) f (fun a b => c ((encN a).minus (encN b)))
  (fun a b => c (((encN a).plus (Channels.constant 1)).minus (encN b))) (fun _ _ => c Channels.zero) (fun p _ => c (rowN p))
theorem rke (f:Formula) (c:Channels→Bool):rk f c = c (rowN (project false f)):=by cases f<;>rfl
noncomputable def pZ (g:Store) (d b:Nat):Nat→Nat→Nat→(Nat→Nat→Nat→Bool)→Bool :=
 Nat.rec (motive:=fun _ => Nat→Nat→(Nat→Nat→Nat→Bool)→Bool) (fun _ _ c => c 0 0 0)
  (fun _ rest pos k c => fc (Nat.add pos (Nat.mod k (Nat.shiftLeft 1 d))) fun r => rk (g r) fun u =>
   Channels.rec (motive:=fun _ => Bool) (fun p n q => rest (Nat.succ r) (Nat.shiftRight k b) fun P N R =>
    c (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) p) P) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) n) N) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) q) R)) u)
theorem pZe (g:Store) (d b n:Nat):∀ pos k c,pZ g d b n pos k c =
   c (pay g d b n pos k).pos (pay g d b n pos k).neg (pay g d b n pos k).rad:=by
 induction n with
 | zero => exact fun _ _ _ => rfl
 | succ n x =>
   intro pos k c
   change (fc (Nat.add pos (Nat.mod k (Nat.shiftLeft 1 d))) fun r => rk (g r) fun u =>
    Channels.rec (motive:=fun _ => Bool) (fun p n' q => pZ g d b n (Nat.succ r) (Nat.shiftRight k b) fun P N R =>
     c (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) p) P) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) n') N) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) q) R)) u) = _
   have e:∀ r,rowN (project false (g r)) = atIndex g r:=fun r => by cases r<;>rfl
   simp only [fce,rke,x,e]; rfl
def nb (m r:Nat):Bool:=Nat.beq (Nat.land 1 (Nat.shiftRight m r)) 0
theorem nbt (m r:Nat):nb m r = true↔m.testBit r = false:=by
 unfold nb Nat.testBit
 change (Nat.beq (1 &&& m >>> r) 0 = true)↔_
 simp
theorem nbl {m i r:Nat} (c:nb (Nat.lor m (Nat.shiftLeft 1 i)) r = true):r ≠ i ∧ nb m r = true:=by
 rw [nbt] at c ⊢
 change (m ||| 1 <<< i).testBit r = false at c
 rw [Nat.testBit_or,Bool.or_eq_false_iff] at c
 refine ⟨?_,c.1⟩
 rintro rfl
 simp [Nat.one_shiftLeft] at c
noncomputable def aM (g:Store):Tree→Store→Nat→Bool :=
 Tree.rec (fun d b n k G m => fc d fun d => fc b fun b => fc k fun k =>
   pZ (fun r => @Bool.rec (fun _ => Formula) (G r) (g r) (nb m r)) d b n 0 k fun P N R => enough ⟨P,N,R⟩)
  (fun i _ _ x y G m => fc i fun i => fc (Nat.lor m (Nat.shiftLeft 1 i)) fun m => x (follow G i false) m && y (follow G i true) m)
theorem aMe (g:Store) (p:Tree):∀ G m,(∀ r,nb m r = true→G r = g r)→aM g p G m = accepts G p:=by
 induction p with
 | s d b n k =>
   intro G m H
   change (fc d fun d => fc b fun b => fc k fun k =>
     pZ (fun r => @Bool.rec (fun _ => Formula) (G r) (g r) (nb m r)) d b n 0 k fun P N R => enough ⟨P,N,R⟩) = _
   have e:(fun r => @Bool.rec (fun _ => Formula) (G r) (g r) (nb m r)) = G:=by
    funext r
    cases c:nb m r
    · rfl
    · exact (H r c).symm
   rw [fce,fce,fce,pZe,e]; rfl
 | d i p q x y =>
   intro G m H
   have K (s:Bool):∀ r,nb (Nat.lor m (Nat.shiftLeft 1 i)) r = true→follow G i s r = g r:=by
    intro r c
    obtain ⟨u,v⟩:=nbl c
    unfold follow
    cases e:Nat.beq r i
    · exact H r v
    · exact (u (Nat.eq_of_beq_eq_true e)).elim
   change (fc i fun i => fc (Nat.lor m (Nat.shiftLeft 1 i)) fun m => aM g p (follow G i false) m && aM g q (follow G i true) m) = _
   rw [fce,fce,x _ _ (K false),y _ _ (K true)]; rfl
noncomputable instance {g:Store} {p:Tree}:Decidable (accepts g p = true) :=
 if h:aM g p g 0 = true then isTrue (aMe g p g 0 (fun _ _ => rfl)▸h) else instDecidableEqBool _ _
end ProximityPrize.SubmissionBinaryLower.ubP.Gap74
-- AG_BIN2_P6_GAP_REPAIR77_V5
namespace ProximityPrize.SubmissionBinaryLower.ubP.Gap74RePair
open Lean (RArray)
open Int.Internal.Linear
open ubP (Formula seen present)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
noncomputable section

abbrev b2 {α : Type} (i : Nat) (x0 x1 : α) : RArray α :=
  .branch (Nat.add i 1) (.leaf x0) (.leaf x1)
abbrev b4 {α : Type} (i : Nat) (x0 x1 x2 x3 : α) : RArray α :=
  .branch (Nat.add i 2) (b2 i x0 x1) (b2 (Nat.add i 2) x2 x3)
abbrev b8 {α : Type} (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 : α) : RArray α :=
  .branch (Nat.add i 4) (b4 i x0 x1 x2 x3) (b4 (Nat.add i 4) x4 x5 x6 x7)
abbrev b16 {α : Type} (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) : RArray α :=
  .branch (Nat.add i 8) (b8 i x0 x1 x2 x3 x4 x5 x6 x7) (b8 (Nat.add i 8) x8 x9 x10 x11 x12 x13 x14 x15)

private def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x

private def fc3 {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) : α :=
  fc x fun x' => fc y fun y' => fc z fun z' => f x' y' z'

def B32 : Nat := 4294967296
def H32 : Nat := 2147483648
def M32 : Nat := 4294967295

structure N3 where
  p : Nat
  n : Nat
  r : Nat

structure NCode where
  neg : Bool
  mag : Nat
  rad : Nat

inductive EncF where
  | atom (v : NCode)
  | alt (l r : EncF)
  | both (l r : EncF)

def encExpr32 (e : Expr) : N3 :=
  @Expr.rec (fun _ => N3)
    (fun k => @Int.casesOn (fun _ => N3) k
      (fun m => ⟨m, 0, m⟩)
      (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul 32 (Nat.succ i)), 0, 1⟩)
    (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun ap an ar =>
      @N3.casesOn (fun _ => N3) b fun bp bn br =>
        ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩)
    (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun ap an ar =>
      @N3.casesOn (fun _ => N3) b fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩)
    (fun _ a => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨an, ap, ar⟩)
    (fun k _ a => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
    (fun _ k a => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
    e

def normN3 (p n r : Nat) : NCode :=
  @Bool.casesOn (fun _ => NCode) (Nat.ble n p)
    ⟨true, Nat.sub n p, r⟩
    ⟨false, Nat.sub p n, r⟩

def encFormula32 (f : Formula) : EncF :=
  @Formula.rec (fun _ => EncF)
    (fun a b =>
      @N3.casesOn (fun _ => EncF) (encExpr32 a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr32 b) fun bp bn br =>
        .atom (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
    (fun a b =>
      @N3.casesOn (fun _ => EncF) (encExpr32 a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr32 b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun _ _ l r => .alt l r)
    (fun _ _ l r => .both l r)
    f

def encTree32 (t : RArray Formula) : RArray EncF :=
  @RArray.rec Formula (fun _ => RArray EncF)
    (fun f => .leaf (encFormula32 f))
    (fun mid _ _ l r => .branch mid l r) t

def rget {α : Type} (t : RArray α) (i : Nat) : α :=
  @RArray.rec α (fun _ => α)
    (fun x => x)
    (fun mid _ _ l r => @Bool.casesOn (fun _ => α) (Nat.blt i mid) r l) t

def rset {α : Type} (t : RArray α) (i : Nat) (v : α) : RArray α :=
  @RArray.rec α (fun _ => RArray α)
    (fun _ => .leaf v)
    (fun mid a b l r => @Bool.casesOn (fun _ => RArray α) (Nat.blt i mid)
      (.branch mid a r) (.branch mid l b)) t

def pickEnc (s : Bool) (ef : EncF) : EncF :=
  @EncF.casesOn (fun _ => EncF) ef
    (fun v => .atom v)
    (fun l r => @Bool.casesOn (fun _ => EncF) s l r)
    (fun l r => .both l r)

def stepEnc (s : Bool) (i : Nat) (t : RArray EncF) : RArray EncF :=
  rset t i (pickEnc s (rget t i))

def projEnc (ef : EncF) : NCode :=
  @EncF.casesOn (fun _ => NCode) ef
    (fun v => v)
    (fun _ _ => ⟨false, 0, 0⟩)
    (fun l _ =>
      @EncF.casesOn (fun _ => NCode) l
        (fun v => v)
        (fun _ _ => ⟨false, 0, 0⟩)
        (fun _ _ => ⟨false, 0, 0⟩))

def overNat32 (p neg r : Nat) : Bool :=
  Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg M32)

def extractTag32 (neg : Bool) (u v : Nat) : Nat :=
  let sh := Nat.mul 32 (Nat.add v 1)
  let borrow := Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
  let d := Nat.add (Nat.land (Nat.shiftRight u sh) M32) borrow
  @Bool.casesOn (fun _ => Nat) (Nat.beq d B32)
    (@Bool.casesOn (fun _ => Nat) (Nat.blt d H32)
      (Nat.add (Nat.shiftLeft (Nat.sub B32 d) 1) (@Bool.casesOn (fun _ => Nat) neg 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _ => Nat) neg 0 1)))
    0

def peelFast32 (p neg v rSign rmg : Nat) (rn : Bool) (rm : Nat) : Nat :=
  let accNeg := Nat.blt p neg
  let accU := @Bool.casesOn (fun _ => Nat) accNeg (Nat.sub p neg) (Nat.sub neg p)
  let ta := extractTag32 accNeg accU v
  @Bool.casesOn (fun _ => Nat) (Nat.beq rmg 1)
    (@Bool.casesOn (fun _ => Nat) (Nat.beq rmg 0)
      (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) rSign)
        (Nat.div (Nat.shiftRight ta 1) rmg) 0)
      (let tr := extractTag32 rn rm v
       let rm2 := Nat.shiftRight tr 1
       @Bool.casesOn (fun _ => Nat) (Nat.beq rm2 0)
         (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
           (Nat.div (Nat.shiftRight ta 1) rm2) 0) 0))
    (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) rSign)
      (Nat.shiftRight ta 1) 0)

def execSym (cur : RArray EncF) (gRule gTerm nRules : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool)
    (fun _ _ _ _ _ => false)
    (fun _ ih sid p neg r cont =>
      @Bool.casesOn (fun _ => Bool) (Nat.blt sid nRules)
        (let tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
         let idx := Nat.land tv 511
         let v := Nat.land (Nat.shiftRight tv 9) 63
         let rSign := Nat.land (Nat.shiftRight tv 15) 1
         let rmg := Nat.shiftRight tv 16
         @NCode.casesOn (fun _ => Bool) (projEnc (rget cur idx)) fun vn vm vr =>
           let a := peelFast32 p neg v rSign rmg vn vm
           @Bool.casesOn (fun _ => Bool) vn
             (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
             (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
        (let pr := Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
         ih (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
         ih (Nat.shiftRight pr 12) p1 n1 r1 cont))

def readSym (u : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (k (Nat.land (Nat.shiftRight u 2) 4095) (Nat.shiftRight u 14))
      (k (Nat.add 64 (Nat.land (Nat.shiftRight u 2) 255)) (Nat.shiftRight u 10)))
    (k (Nat.land (Nat.shiftRight u 1) 63) (Nat.shiftRight u 7))

def runSyms (cur : RArray EncF) (gRule gTerm nRules : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Bool) → Bool)
    (fun p neg r u cont => overNat32 p neg r && cont u)
    (fun _ ih p neg r u cont =>
      readSym u fun sid u' =>
      execSym cur gRule gTerm nRules 32 sid p neg r fun p' n' r' =>
      ih p' n' r' u' cont)

def readW (u : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (let wb := Nat.land (Nat.shiftRight u 2) 31
       let u1 := Nat.shiftRight u 7
       k (Nat.add 1 (Nat.land u1 (Nat.sub (Nat.shiftLeft 1 wb) 1))) (Nat.shiftRight u1 wb))
      (k (Nat.add 2 (Nat.land (Nat.shiftRight u 2) 15)) (Nat.shiftRight u 6)))
    (k 1 (Nat.shiftRight u 1))

def runSeeds (cur : RArray EncF) (gRule gTerm nRules np : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Bool) → Bool)
    (fun p neg r u cont => runSyms cur gRule gTerm nRules np p neg r u cont)
    (fun _ ih p neg r u cont =>
      let idx := Nat.land u 511
      readW (Nat.shiftRight u 9) fun w u' =>
      @NCode.casesOn (fun _ => Bool) (projEnc (rget cur idx)) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r' => ih p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r' => ih p' n' r' u' cont))

def evalLeaf (cur : RArray EncF) (gRule gTerm nRules u : Nat) (cont : Nat → Bool) : Bool :=
  runSeeds cur gRule gTerm nRules (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) cont

def evalTree (gRule gTerm nRules : Nat) (zLD : RArray Nat) :
    Nat → RArray EncF → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => RArray EncF → Nat → (Nat → Bool) → Bool)
    (fun _ _ _ => false)
    (fun _ ih cur u cont =>
      let tag := Nat.land u 3
      let u1 := Nat.shiftRight u 2
      @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
        (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
          (evalLeaf cur gRule gTerm nRules u1 cont)
          (ih cur (rget zLD (Nat.land u1 4095)) (fun _ => cont (Nat.shiftRight u1 12))))
        (let idx := Nat.land u1 511
         ih (stepEnc false idx cur) (Nat.shiftRight u1 9) (fun uR => ih (stepEnc true idx cur) uR cont)))

inductive RTree where
  | d (i : Nat) (l r : RTree)
  | c (u : Nat)

def validStream (gRule gTerm nRules : Nat) (zLD : RArray Nat) (cur : RArray EncF) (u : Nat) : Bool :=
  evalTree gRule gTerm nRules zLD 256 cur u (fun _ => true)

def validRTree (gRule gTerm nRules : Nat) (zLD : RArray Nat) : RTree → RArray EncF → Bool :=
  @RTree.rec (fun _ => RArray EncF → Bool)
    (fun i _ _ ihl ihr cur => ihl (stepEnc false i cur) && ihr (stepEnc true i cur))
    (fun u cur => validStream gRule gTerm nRules zLD cur u)

section Sound

private theorem fc_eq {α : Type} (x : Nat) (f : Nat → α) : fc x f = f x := by cases x <;> rfl
private theorem fc3_eq {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) : fc3 x y z f = f x y z := by
  simp only [fc3, fc_eq]
private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem shift1_eq (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, one_mul]

private def addL : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

private def scaleL (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => c * x :: scaleL c xs

private def unitL : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: unitL n

private def dotV (ctx : Context) (i : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * ctx.get i + dotV ctx (i + 1) cs

private def dotI (ctx : Context) : List Int → Int
  | [] => 0
  | c :: cs => c + dotV ctx 0 cs

private def evalB (B : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + B * evalB B cs

private def sumAbs : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + sumAbs cs

private theorem dotV_addL (ctx : Context) : ∀ (i : Nat) (f g : List Int),
    dotV ctx i (addL f g) = dotV ctx i f + dotV ctx i g
  | _, [], g => by simp [addL, dotV]
  | _, x :: f, [] => by simp [addL, dotV]
  | i, x :: f, y :: g => by simp only [addL, dotV, dotV_addL ctx (i + 1) f g]; ring

private theorem dotI_addL (ctx : Context) : ∀ (f g : List Int),
    dotI ctx (addL f g) = dotI ctx f + dotI ctx g
  | [], g => by simp [addL, dotI]
  | x :: f, [] => by simp [addL, dotI]
  | x :: f, y :: g => by simp only [addL, dotI, dotV_addL]; ring

private theorem dotV_scaleL (ctx : Context) (c : Int) : ∀ (i : Nat) (f : List Int),
    dotV ctx i (scaleL c f) = c * dotV ctx i f
  | _, [] => by simp [scaleL, dotV]
  | i, x :: f => by simp only [scaleL, dotV, dotV_scaleL ctx c (i + 1) f]; ring

private theorem dotI_scaleL (ctx : Context) (c : Int) : ∀ (f : List Int),
    dotI ctx (scaleL c f) = c * dotI ctx f
  | [] => by simp [scaleL, dotI]
  | x :: f => by simp only [scaleL, dotI, dotV_scaleL]; ring

private theorem evalB_addL (B : Int) : ∀ (f g : List Int),
    evalB B (addL f g) = evalB B f + evalB B g
  | [], g => by simp [addL, evalB]
  | x :: f, [] => by simp [addL, evalB]
  | x :: f, y :: g => by simp only [evalB, addL, evalB_addL B f g]; ring

private theorem evalB_scaleL (B c : Int) : ∀ (f : List Int),
    evalB B (scaleL c f) = c * evalB B f
  | [] => by simp [scaleL, evalB]
  | x :: f => by simp only [scaleL, evalB, evalB_scaleL B c f]; ring

private theorem sumAbs_addL : ∀ (f g : List Int), sumAbs (addL f g) ≤ sumAbs f + sumAbs g
  | [], g => by simp [addL, sumAbs]
  | x :: f, [] => by simp [addL, sumAbs]
  | x :: f, y :: g => by
    have ih := sumAbs_addL f g
    have hxy : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
    simp only [addL, sumAbs]; omega

private theorem sumAbs_scaleL (c : Int) : ∀ (f : List Int), sumAbs (scaleL c f) ≤ c.natAbs * sumAbs f
  | [] => by simp [scaleL, sumAbs]
  | x :: f => by
    have ih := sumAbs_scaleL c f
    simp only [scaleL, sumAbs, Int.natAbs_mul, Nat.mul_add]; omega

private theorem dotV_unitL (ctx : Context) : ∀ (i j : Nat), dotV ctx i (unitL j) = ctx.get (i + j)
  | i, 0 => by simp [unitL, dotV]
  | i, j + 1 => by
    simp only [unitL, dotV, zero_mul, zero_add, dotV_unitL ctx (i + 1) j]
    congr 1; omega

private theorem evalB_unitL (B : Int) : ∀ (j : Nat), evalB B (unitL j) = B ^ j
  | 0 => by simp [unitL, evalB]
  | j + 1 => by simp only [unitL, evalB, zero_add, evalB_unitL B j, pow_succ']

private theorem sumAbs_unitL : ∀ (j : Nat), sumAbs (unitL j) = 1
  | 0 => by decide
  | j + 1 => by simp [unitL, sumAbs, sumAbs_unitL j]

private theorem evalB_zero_of_lt (B : Int) (hB : 0 < B) : ∀ (cs : List Int),
    (sumAbs cs : Int) < B → evalB B cs = 0 → ∀ (ctx : Context) (i : Nat), dotV ctx i cs = 0
  | [], _, _, _, _ => rfl
  | c :: cs, hrad, hev, ctx, i => by
    simp only [sumAbs, Nat.cast_add] at hrad
    simp only [evalB] at hev
    have htail_zero : evalB B cs = 0 := by
      by_contra hne
      have habs : 1 ≤ |evalB B cs| := Int.one_le_abs hne
      have hc : |c| = (c.natAbs : Int) := Int.abs_eq_natAbs c
      have hmul : B ≤ |B * evalB B cs| := by
        rw [abs_mul, abs_of_pos hB]
        exact le_mul_of_one_le_right (le_of_lt hB) habs
      have hbc : B * evalB B cs = -c := by omega
      rw [hbc, abs_neg, hc] at hmul
      omega
    have hc0 : c = 0 := by rw [htail_zero, mul_zero, add_zero] at hev; exact hev
    have ih := evalB_zero_of_lt B hB cs (by omega) htail_zero ctx (i + 1)
    simp only [dotV, hc0, zero_mul, zero_add, ih]

private def exprL : Expr → List Int
  | .num k => [k]
  | .var i => 0 :: unitL i
  | .add a b => addL (exprL a) (exprL b)
  | .sub a b => addL (exprL a) (scaleL (-1) (exprL b))
  | .neg a => scaleL (-1) (exprL a)
  | .mulL c a => scaleL c (exprL a)
  | .mulR a c => scaleL c (exprL a)

private theorem dotI_exprL (ctx : Context) : ∀ (e : Expr), dotI ctx (exprL e) = e.denote ctx
  | .num k => by simp [exprL, dotI, dotV, Expr.denote]
  | .var i => by simp [exprL, dotI, Expr.denote, Var.denote, dotV_unitL]
  | .add a b => by simp [exprL, dotI_addL, dotI_exprL ctx a, dotI_exprL ctx b, Expr.denote]
  | .sub a b => by simp [exprL, dotI_addL, dotI_scaleL, dotI_exprL ctx a, dotI_exprL ctx b, Expr.denote]; ring
  | .neg a => by simp [exprL, dotI_scaleL, dotI_exprL ctx a, Expr.denote]
  | .mulL c a => by simp [exprL, dotI_scaleL, dotI_exprL ctx a, Expr.denote]
  | .mulR a c => by simp [exprL, dotI_scaleL, dotI_exprL ctx a, Expr.denote]; ring

private theorem encExpr32_spec : ∀ (e : Expr),
    evalB (B32 : Int) (exprL e) = ((encExpr32 e).p : Int) - (encExpr32 e).n ∧
    sumAbs (exprL e) ≤ (encExpr32 e).r
  | .num k => by
    cases k with
    | ofNat m => simp [exprL, encExpr32, evalB, sumAbs]
    | negSucc m =>
      simp only [exprL, encExpr32, evalB, sumAbs, Int.negSucc_eq, Nat.succ_eq_add_one]
      constructor
      · push_cast; ring
      · have : (-(↑m + 1 : Int)).natAbs = m + 1 := by omega
        omega
  | .var i => by
    simp only [exprL, encExpr32, evalB, evalB_unitL, sumAbs, sumAbs_unitL, nat_mul_eq, shift1_eq, Nat.succ_eq_add_one]
    constructor
    · simp only [Nat.cast_zero, sub_zero, zero_add, B32]
      have h32 : ((4294967296 : Nat) : Int) = (2 : Int) ^ 32 := by norm_num
      rw [h32, ← pow_succ', ← pow_mul, mul_comm 32 (i + 1)]
      norm_cast
    · omega
  | .add a b => by
    obtain ⟨ha1, ha2⟩ := encExpr32_spec a
    obtain ⟨hb1, hb2⟩ := encExpr32_spec b
    refine ⟨?_, ?_⟩
    · change evalB _ (addL (exprL a) (exprL b)) = ↑((encExpr32 a).p + (encExpr32 b).p) - ↑((encExpr32 a).n + (encExpr32 b).n)
      rw [evalB_addL, ha1, hb1]; push_cast; ring
    · exact le_trans (sumAbs_addL _ _) (Nat.add_le_add ha2 hb2)
  | .sub a b => by
    obtain ⟨ha1, ha2⟩ := encExpr32_spec a
    obtain ⟨hb1, hb2⟩ := encExpr32_spec b
    refine ⟨?_, ?_⟩
    · change evalB _ (addL (exprL a) (scaleL (-1) (exprL b))) =
        ↑((encExpr32 a).p + (encExpr32 b).n) - ↑((encExpr32 a).n + (encExpr32 b).p)
      rw [evalB_addL, evalB_scaleL, ha1, hb1]; push_cast; ring
    · change sumAbs (addL (exprL a) (scaleL (-1) (exprL b))) ≤ (encExpr32 a).r + (encExpr32 b).r
      have h1 := sumAbs_scaleL (-1) (exprL b)
      have h2 := sumAbs_addL (exprL a) (scaleL (-1) (exprL b))
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at h1; omega
  | .neg a => by
    obtain ⟨ha1, ha2⟩ := encExpr32_spec a
    refine ⟨?_, ?_⟩
    · change evalB _ (scaleL (-1) (exprL a)) = ↑(encExpr32 a).n - ↑(encExpr32 a).p
      rw [evalB_scaleL, ha1]; ring
    · have h1 := sumAbs_scaleL (-1) (exprL a)
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at h1; exact le_trans h1 ha2
  | .mulL c a | .mulR a c => by
    obtain ⟨ha1, ha2⟩ := encExpr32_spec a
    cases c with
    | ofNat m =>
      refine ⟨?_, ?_⟩
      · change evalB _ (scaleL (Int.ofNat m) (exprL a)) = ↑(m * (encExpr32 a).p) - ↑(m * (encExpr32 a).n)
        rw [evalB_scaleL, ha1]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
      · have h1 := sumAbs_scaleL (Int.ofNat m) (exprL a)
        change sumAbs _ ≤ m * (encExpr32 a).r
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h1
        exact le_trans h1 (Nat.mul_le_mul_left m ha2)
    | negSucc m =>
      refine ⟨?_, ?_⟩
      · change evalB _ (scaleL (Int.negSucc m) (exprL a)) = ↑((m + 1) * (encExpr32 a).n) - ↑((m + 1) * (encExpr32 a).p)
        rw [evalB_scaleL, ha1, Int.negSucc_eq]; push_cast; ring
      · have h1 := sumAbs_scaleL (Int.negSucc m) (exprL a)
        change sumAbs _ ≤ (m + 1) * (encExpr32 a).r
        have hna : (Int.negSucc m).natAbs = m + 1 := rfl
        rw [hna] at h1
        exact le_trans h1 (Nat.mul_le_mul_left (m + 1) ha2)

def Good (ctx : Context) (p n r : Nat) : Prop :=
  ∃ cs : List Int, dotI ctx cs ≤ 0 ∧ evalB (B32 : Int) cs = (p : Int) - n ∧ sumAbs cs ≤ r

def GoodNC (ctx : Context) (nc : NCode) : Prop :=
  if nc.neg then Good ctx 0 nc.mag nc.rad else Good ctx nc.mag 0 nc.rad

def seenEnc (ctx : Context) : EncF → Prop
  | .atom nc => GoodNC ctx nc
  | .alt l r => seenEnc ctx l ∨ seenEnc ctx r
  | .both l r => seenEnc ctx l ∧ seenEnc ctx r

def presentEnc (ctx : Context) : RArray EncF → Prop
  | .leaf ef => seenEnc ctx ef
  | .branch _ l r => presentEnc ctx l ∧ presentEnc ctx r

private theorem good_zero (ctx : Context) : Good ctx 0 0 0 :=
  ⟨[], by simp [dotI, dotV], by simp [evalB], by simp [sumAbs]⟩

private theorem good_normN3 {ctx : Context} {p n r : Nat} (h : Good ctx p n r) :
    GoodNC ctx (normN3 p n r) := by
  obtain ⟨cs, hd, he, hr⟩ := h
  unfold normN3 GoodNC
  cases hb : Nat.ble n p with
  | false =>
    dsimp only; rw [if_pos rfl]
    have hlt : p < n := by
      have : ¬ (n ≤ p) := fun hle => by rw [Nat.ble_eq.mpr hle] at hb; cases hb
      omega
    exact ⟨cs, hd, by rw [he, nat_sub_eq]; omega, hr⟩
  | true =>
    dsimp only; rw [if_neg Bool.false_ne_true]
    have hle : n ≤ p := Nat.ble_eq.mp hb
    exact ⟨cs, hd, by rw [he, nat_sub_eq]; omega, hr⟩

private theorem good_add_nc {ctx : Context} {p n r : Nat} {nc : NCode}
    (w : Nat) (h1 : Good ctx p n r) (h2 : GoodNC ctx nc) :
    (nc.neg = false → Good ctx (Nat.add p (Nat.mul w nc.mag)) n (Nat.add r (Nat.mul w nc.rad))) ∧
    (nc.neg = true → Good ctx p (Nat.add n (Nat.mul w nc.mag)) (Nat.add r (Nat.mul w nc.rad))) := by
  obtain ⟨c1, hd1, he1, hr1⟩ := h1
  have step : ∀ {p2 n2 r2 : Nat}, Good ctx p2 n2 r2 →
      Good ctx (Nat.add p (Nat.mul w p2)) (Nat.add n (Nat.mul w n2)) (Nat.add r (Nat.mul w r2)) := by
    rintro p2 n2 r2 ⟨c2, hd2, he2, hr2⟩
    refine ⟨addL c1 (scaleL w c2), ?_, ?_, ?_⟩
    · rw [dotI_addL, dotI_scaleL]
      have hw : (0 : Int) ≤ w := Int.natCast_nonneg w
      nlinarith
    · simp only [nat_add_eq, nat_mul_eq]
      rw [evalB_addL, evalB_scaleL, he1, he2]; push_cast; ring
    · have ha := sumAbs_addL c1 (scaleL w c2)
      have hs := sumAbs_scaleL (w : Int) c2
      simp only [Int.natAbs_natCast] at hs
      have hm := Nat.mul_le_mul_left w hr2
      simp only [nat_add_eq, nat_mul_eq]; omega
  constructor
  · intro hf
    unfold GoodNC at h2; rw [hf, if_neg Bool.false_ne_true] at h2
    have := step h2; simpa [nat_add_eq, nat_mul_eq] using this
  · intro ht
    unfold GoodNC at h2; rw [ht, if_pos rfl] at h2
    have := step h2; simpa [nat_add_eq, nat_mul_eq] using this

private theorem encFormula32_sound {ctx : Context} : ∀ {f : Formula}, seen ctx f → seenEnc ctx (encFormula32 f)
  | .le a b, h => by
    change a.denote ctx ≤ b.denote ctx at h
    obtain ⟨ha1, ha2⟩ := encExpr32_spec a
    obtain ⟨hb1, hb2⟩ := encExpr32_spec b
    change GoodNC ctx (@N3.casesOn (fun _ => NCode) (encExpr32 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encExpr32 b) fun bp bn br =>
        normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br))
    cases h1 : encExpr32 a with | mk ap an ar =>
    cases h2 : encExpr32 b with | mk bp bn br =>
    rw [h1] at ha1 ha2; rw [h2] at hb1 hb2; dsimp only at ha1 ha2 hb1 hb2 ⊢
    apply good_normN3
    refine ⟨addL (exprL a) (scaleL (-1) (exprL b)), ?_, ?_, ?_⟩
    · rw [dotI_addL, dotI_scaleL, dotI_exprL, dotI_exprL]; omega
    · rw [evalB_addL, evalB_scaleL, ha1, hb1]; simp only [nat_add_eq]; push_cast; ring
    · have s1 := sumAbs_scaleL (-1) (exprL b)
      have s2 := sumAbs_addL (exprL a) (scaleL (-1) (exprL b))
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at s1
      simp only [nat_add_eq]; omega
  | .lt a b, h => by
    change a.denote ctx < b.denote ctx at h
    obtain ⟨ha1, ha2⟩ := encExpr32_spec a
    obtain ⟨hb1, hb2⟩ := encExpr32_spec b
    change GoodNC ctx (@N3.casesOn (fun _ => NCode) (encExpr32 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encExpr32 b) fun bp bn br =>
        normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br)))
    cases h1 : encExpr32 a with | mk ap an ar =>
    cases h2 : encExpr32 b with | mk bp bn br =>
    rw [h1] at ha1 ha2; rw [h2] at hb1 hb2; dsimp only at ha1 ha2 hb1 hb2 ⊢
    apply good_normN3
    refine ⟨addL (addL (exprL a) [1]) (scaleL (-1) (exprL b)), ?_, ?_, ?_⟩
    · rw [dotI_addL, dotI_addL, dotI_scaleL, dotI_exprL, dotI_exprL]
      simp only [dotI, dotV, add_zero]; omega
    · rw [evalB_addL, evalB_addL, evalB_scaleL, ha1, hb1]
      simp only [evalB, mul_zero, add_zero, nat_add_eq, Nat.succ_eq_add_one]; push_cast; ring
    · have s1 := sumAbs_scaleL (-1) (exprL b)
      have s2 := sumAbs_addL (exprL a) [1]
      have s3 := sumAbs_addL (addL (exprL a) [1]) (scaleL (-1) (exprL b))
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul, sumAbs] at s1 s2
      simp only [nat_add_eq, Nat.succ_eq_add_one]; omega
  | .alt _ _, h => h.imp encFormula32_sound encFormula32_sound
  | .both _ _, h => ⟨encFormula32_sound h.1, encFormula32_sound h.2⟩

theorem encTree32_present {ctx : Context} : ∀ {t : RArray Formula}, present ctx t → presentEnc ctx (encTree32 t)
  | .leaf _, h => encFormula32_sound h
  | .branch _ _ _, h => ⟨encTree32_present h.1, encTree32_present h.2⟩

private theorem rget_present {ctx : Context} : ∀ {t : RArray EncF}, presentEnc ctx t → ∀ i, seenEnc ctx (rget t i)
  | .leaf _, h, _ => h
  | .branch mid _ _, h, i => by
    change seenEnc ctx (@Bool.casesOn (fun _ => EncF) (Nat.blt i mid) (rget _ i) (rget _ i))
    cases Nat.blt i mid
    · exact rget_present h.2 i
    · exact rget_present h.1 i

private theorem rset_present {ctx : Context} : ∀ {t : RArray EncF}, presentEnc ctx t → ∀ i {v},
    seenEnc ctx v → presentEnc ctx (rset t i v)
  | .leaf _, _, _, _, hv => hv
  | .branch mid _ _, h, i, v, hv => by
    change presentEnc ctx (@Bool.casesOn (fun _ => RArray EncF) (Nat.blt i mid)
      (.branch mid _ (rset _ i v)) (.branch mid (rset _ i v) _))
    cases Nat.blt i mid
    · exact ⟨h.1, rset_present h.2 i hv⟩
    · exact ⟨rset_present h.1 i hv, h.2⟩

theorem pickEnc_sound {ctx : Context} : ∀ {ef : EncF}, seenEnc ctx ef →
    seenEnc ctx (pickEnc false ef) ∨ seenEnc ctx (pickEnc true ef)
  | .atom _, h => Or.inl h
  | .alt _ _, h => h
  | .both _ _, h => Or.inl h

theorem stepEnc_sound {ctx : Context} {t : RArray EncF} (h : presentEnc ctx t) (i : Nat) :
    presentEnc ctx (stepEnc false i t) ∨ presentEnc ctx (stepEnc true i t) :=
  (pickEnc_sound (rget_present h i)).imp (rset_present h i) (rset_present h i)

theorem bkE {ctx : Context} {t : RArray EncF} (i : Nat)
    (l : presentEnc ctx (stepEnc false i t) → False)
    (r : presentEnc ctx (stepEnc true i t) → False)
    (h : presentEnc ctx t) : False :=
  (stepEnc_sound h i).elim l r

private theorem projEnc_sound {ctx : Context} : ∀ {ef : EncF}, seenEnc ctx ef → GoodNC ctx (projEnc ef)
  | .atom _, h => h
  | .alt _ _, _ => by unfold projEnc GoodNC; exact good_zero ctx
  | .both l _, h => by
    cases l with
    | atom _ => exact h.1
    | alt _ _ => unfold projEnc GoodNC; exact good_zero ctx
    | both _ _ => unfold projEnc GoodNC; exact good_zero ctx

private theorem overNat32_false {ctx : Context} {p n r : Nat}
    (hg : Good ctx p n r) (ho : overNat32 p n r = true) : False := by
  obtain ⟨cs, hd, hev, hr⟩ := hg
  simp only [overNat32, Bool.and_eq_true, Nat.ble_eq, nat_add_eq, M32] at ho
  cases cs with
  | nil => simp only [evalB] at hev; omega
  | cons c0 tail =>
    simp only [dotI] at hd
    simp only [evalB] at hev
    simp only [sumAbs] at hr
    have hB : (B32 : Int) = 4294967296 := rfl
    have hBpos : (0 : Int) < (B32 : Int) := by rw [hB]; omega
    have htail_zero : evalB (B32 : Int) tail = 0 := by
      by_contra hne
      have habs : 1 ≤ |evalB (B32 : Int) tail| := Int.one_le_abs hne
      have hmul : (B32 : Int) ≤ |(B32 : Int) * evalB (B32 : Int) tail| := by
        rw [abs_mul, abs_of_pos hBpos]
        exact le_mul_of_one_le_right (le_of_lt hBpos) habs
      have hc0 : |c0| = (c0.natAbs : Int) := Int.abs_eq_natAbs c0
      have hdiff : (B32 : Int) * evalB (B32 : Int) tail = (p : Int) - n - c0 := by omega
      rw [hdiff] at hmul
      have htri : |(p : Int) - n - c0| ≤ |(p : Int) - n| + |c0| := abs_sub ((p : Int) - n) c0
      have hpn : |(p : Int) - n| = (p : Int) - n := abs_of_nonneg (by omega)
      rw [hpn, hc0] at htri
      omega
    have hrad_lt : (sumAbs tail : Int) < (B32 : Int) := by omega
    have hdot0 := evalB_zero_of_lt (B32 : Int) hBpos tail hrad_lt htail_zero ctx 0
    rw [htail_zero, mul_zero, add_zero] at hev
    rw [hdot0, add_zero] at hd
    omega

private theorem execSym_succ (cur : RArray EncF) (gRule gTerm nRules fuel sid p neg r : Nat)
    (cont : Nat → Nat → Nat → Bool) :
    execSym cur gRule gTerm nRules (fuel + 1) sid p neg r cont =
    @Bool.casesOn (fun _ => Bool) (Nat.blt sid nRules)
      (let tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
       let idx := Nat.land tv 511
       let v := Nat.land (Nat.shiftRight tv 9) 63
       let rSign := Nat.land (Nat.shiftRight tv 15) 1
       let rmg := Nat.shiftRight tv 16
       @NCode.casesOn (fun _ => Bool) (projEnc (rget cur idx)) fun vn vm vr =>
         let a := peelFast32 p neg v rSign rmg vn vm
         @Bool.casesOn (fun _ => Bool) vn
           (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
           (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
      (let pr := Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
       execSym cur gRule gTerm nRules fuel (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
       execSym cur gRule gTerm nRules fuel (Nat.shiftRight pr 12) p1 n1 r1 cont) := rfl

private theorem execSym_false {ctx : Context} {cur : RArray EncF} (hcur : presentEnc ctx cur)
    (gRule gTerm nRules : Nat) (fuel : Nat) :
    ∀ sid p neg r cont,
    Good ctx p neg r →
    (∀ p' n' r', Good ctx p' n' r' → cont p' n' r' = false) →
    execSym cur gRule gTerm nRules fuel sid p neg r cont = false := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro sid p neg r cont hg hcont
    rw [execSym_succ]
    cases Nat.blt sid nRules <;> dsimp only
    · set tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
      set idx := Nat.land tv 511
      have hnc : GoodNC ctx (projEnc (rget cur idx)) := projEnc_sound (rget_present hcur idx)
      cases hpr : projEnc (rget cur idx) with
      | mk vn vm vr =>
        rw [hpr] at hnc; dsimp only
        have hcomb := good_add_nc (peelFast32 p neg (Nat.land (Nat.shiftRight tv 9) 63) (Nat.land (Nat.shiftRight tv 15) 1) (Nat.shiftRight tv 16) vn vm) hg hnc
        cases vn <;> dsimp only <;> rw [fc3_eq]
        · exact hcont _ _ _ (hcomb.1 rfl)
        · exact hcont _ _ _ (hcomb.2 rfl)
    · exact ih _ p neg r _ hg fun p1 n1 r1 hg1 => ih _ p1 n1 r1 cont hg1 hcont

private theorem execSym_cont_false (cur : RArray EncF) (gRule gTerm nRules : Nat) (fuel : Nat) :
    ∀ sid p neg r cont,
    (∀ p' n' r', cont p' n' r' = false) →
    execSym cur gRule gTerm nRules fuel sid p neg r cont = false := by
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro sid p neg r cont hcont
    rw [execSym_succ]
    cases Nat.blt sid nRules <;> dsimp only
    · cases projEnc (rget cur _) with
      | mk vn vm vr =>
        dsimp only; cases vn <;> dsimp only <;> rw [fc3_eq] <;> exact hcont _ _ _
    · exact ih _ p neg r _ fun p1 n1 r1 => ih _ p1 n1 r1 cont hcont

private theorem readSym_false (u : Nat) (k : Nat → Nat → Bool)
    (h : ∀ s u', k s u' = false) : readSym u k = false := by
  unfold readSym
  cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private theorem readW_false (u : Nat) (k : Nat → Nat → Bool)
    (h : ∀ w u', k w u' = false) : readW u k = false := by
  unfold readW
  cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private theorem runSyms_succ (cur : RArray EncF) (gRule gTerm nRules np p neg r u : Nat)
    (cont : Nat → Bool) :
    runSyms cur gRule gTerm nRules (np + 1) p neg r u cont =
    readSym u (fun sid u' =>
      execSym cur gRule gTerm nRules 32 sid p neg r fun p' n' r' =>
      runSyms cur gRule gTerm nRules np p' n' r' u' cont) := rfl

private theorem runSyms_false {ctx : Context} {cur : RArray EncF} (hcur : presentEnc ctx cur)
    (gRule gTerm nRules : Nat) (np : Nat) :
    ∀ p neg r u cont, Good ctx p neg r →
    runSyms cur gRule gTerm nRules np p neg r u cont = false := by
  induction np with
  | zero =>
    intro p neg r u cont hg
    change (overNat32 p neg r && cont u) = false
    cases ho : overNat32 p neg r
    · rfl
    · exact False.elim (overNat32_false hg ho)
  | succ np ih =>
    intro p neg r u cont hg
    rw [runSyms_succ]
    apply readSym_false; intro sid u'
    exact execSym_false hcur gRule gTerm nRules 32 sid p neg r _ hg fun p' n' r' hg' => ih p' n' r' u' cont hg'

private theorem runSyms_cont_false (cur : RArray EncF) (gRule gTerm nRules : Nat) (np : Nat) :
    ∀ p neg r u cont, (∀ u', cont u' = false) →
    runSyms cur gRule gTerm nRules np p neg r u cont = false := by
  induction np with
  | zero =>
    intro p neg r u cont hc
    change (overNat32 p neg r && cont u) = false
    rw [hc]; cases overNat32 p neg r <;> rfl
  | succ np ih =>
    intro p neg r u cont hc
    rw [runSyms_succ]
    apply readSym_false; intro sid u'
    exact execSym_cont_false cur gRule gTerm nRules 32 sid p neg r _ fun p' n' r' => ih p' n' r' u' cont hc

private theorem runSeeds_succ (cur : RArray EncF) (gRule gTerm nRules np ns p neg r u : Nat)
    (cont : Nat → Bool) :
    runSeeds cur gRule gTerm nRules np (ns + 1) p neg r u cont =
    readW (Nat.shiftRight u 9) (fun w u' =>
      @NCode.casesOn (fun _ => Bool) (projEnc (rget cur (Nat.land u 511))) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            runSeeds cur gRule gTerm nRules np ns p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            runSeeds cur gRule gTerm nRules np ns p' n' r' u' cont)) := rfl

private theorem runSeeds_false {ctx : Context} {cur : RArray EncF} (hcur : presentEnc ctx cur)
    (gRule gTerm nRules np : Nat) (ns : Nat) :
    ∀ p neg r u cont, Good ctx p neg r →
    runSeeds cur gRule gTerm nRules np ns p neg r u cont = false := by
  induction ns with
  | zero => intro p neg r u cont hg; exact runSyms_false hcur gRule gTerm nRules np p neg r u cont hg
  | succ ns ih =>
    intro p neg r u cont hg
    rw [runSeeds_succ]
    apply readW_false; intro w u'
    have hnc := projEnc_sound (rget_present hcur (Nat.land u 511))
    cases hpr : projEnc (rget cur (Nat.land u 511)) with
    | mk vn vm vr =>
      rw [hpr] at hnc; dsimp only
      have hcomb := good_add_nc w hg hnc
      cases vn <;> dsimp only <;> rw [fc3_eq]
      · exact ih _ _ _ _ _ (hcomb.1 rfl)
      · exact ih _ _ _ _ _ (hcomb.2 rfl)

private theorem runSeeds_cont_false (cur : RArray EncF) (gRule gTerm nRules np : Nat) (ns : Nat) :
    ∀ p neg r u cont, (∀ u', cont u' = false) →
    runSeeds cur gRule gTerm nRules np ns p neg r u cont = false := by
  induction ns with
  | zero => intro p neg r u cont hc; exact runSyms_cont_false cur gRule gTerm nRules np p neg r u cont hc
  | succ ns ih =>
    intro p neg r u cont hc
    rw [runSeeds_succ]
    apply readW_false; intro w u'
    cases projEnc (rget cur _) with
    | mk vn vm vr =>
      dsimp only
      cases vn <;> dsimp only <;> rw [fc3_eq] <;> exact ih _ _ _ _ _ hc

private theorem evalTree_succ (gRule gTerm nRules : Nat) (zLD : RArray Nat)
    (depth : Nat) (cur : RArray EncF) (u : Nat) (cont : Nat → Bool) :
    evalTree gRule gTerm nRules zLD (depth + 1) cur u cont =
    (let tag := Nat.land u 3
     let u1 := Nat.shiftRight u 2
     @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
       (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
         (evalLeaf cur gRule gTerm nRules u1 cont)
         (evalTree gRule gTerm nRules zLD depth cur (rget zLD (Nat.land u1 4095)) (fun _ => cont (Nat.shiftRight u1 12))))
       (let idx := Nat.land u1 511
        evalTree gRule gTerm nRules zLD depth (stepEnc false idx cur) (Nat.shiftRight u1 9)
          (fun uR => evalTree gRule gTerm nRules zLD depth (stepEnc true idx cur) uR cont))) := rfl

private theorem evalTree_cont_false (gRule gTerm nRules : Nat) (zLD : RArray Nat) (depth : Nat) :
    ∀ cur u cont, (∀ u', cont u' = false) →
    evalTree gRule gTerm nRules zLD depth cur u cont = false := by
  induction depth with
  | zero => intro _ _ _ _; rfl
  | succ depth ih =>
    intro cur u cont hc
    rw [evalTree_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · unfold evalLeaf
        exact runSeeds_cont_false cur gRule gTerm nRules _ _ 0 0 0 _ cont hc
      · exact ih cur _ _ fun _ => hc _
    · exact ih _ _ _ fun _ => ih _ _ _ hc

private theorem evalTree_false {ctx : Context} (gRule gTerm nRules : Nat) (zLD : RArray Nat) (depth : Nat) :
    ∀ cur u cont, presentEnc ctx cur →
    evalTree gRule gTerm nRules zLD depth cur u cont = false := by
  induction depth with
  | zero => intro _ _ _ _; rfl
  | succ depth ih =>
    intro cur u cont hcur
    rw [evalTree_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · unfold evalLeaf
        exact runSeeds_false hcur gRule gTerm nRules _ _ 0 0 0 _ cont (good_zero ctx)
      · exact ih cur _ _ hcur
    · cases stepEnc_sound hcur (Nat.land (Nat.shiftRight u 2) 511) with
      | inl hL => exact ih _ _ _ hL
      | inr hR => exact evalTree_cont_false gRule gTerm nRules zLD depth _ _ _ fun _ => ih _ _ _ hR

theorem streamFalse (gRule gTerm nRules : Nat) (zLD : RArray Nat)
    {c : Context} {cur : RArray EncF} (u : Nat)
    (h : presentEnc c cur) (ok : validStream gRule gTerm nRules zLD cur u = true) : False := by
  have hf : validStream gRule gTerm nRules zLD cur u = false :=
    evalTree_false gRule gTerm nRules zLD 256 cur u _ h
  rw [hf] at ok
  exact Bool.false_ne_true ok

theorem rtreeFalse (gRule gTerm nRules : Nat) (zLD : RArray Nat)
    {c : Context} {cur : RArray EncF} (p : RTree)
    (h : presentEnc c cur) (ok : validRTree gRule gTerm nRules zLD p cur = true) : False := by
  induction p generalizing cur with
  | c u => exact streamFalse gRule gTerm nRules zLD u h ok
  | d i l r ihl ihr =>
    change (validRTree gRule gTerm nRules zLD l (stepEnc false i cur) &&
            validRTree gRule gTerm nRules zLD r (stepEnc true i cur)) = true at ok
    rw [Bool.and_eq_true] at ok
    exact (stepEnc_sound h i).elim (fun hL => ihl hL ok.1) (fun hR => ihr hR ok.2)

def tautAlt32 (f : Formula) : Bool :=
  match f with
  | .alt (.le a b) (.le c d) =>
    let ea := encExpr32 a; let eb := encExpr32 b
    let ec := encExpr32 c; let ed := encExpr32 d
    overNat32
      (Nat.add (Nat.add (Nat.add eb.p ea.n) (Nat.add ed.p ec.n)) 2)
      (Nat.add (Nat.add eb.n ea.p) (Nat.add ed.n ec.p))
      (Nat.add (Nat.add (Nat.add ea.r eb.r) (Nat.add ec.r ed.r)) 2)
  | _ => false

theorem tautAlt32_sound {ctx : Context} {f : Formula} (ok : tautAlt32 f = true) : seen ctx f := by
  cases f with
  | le _ _ | lt _ _ | both _ _ => cases ok
  | alt f1 f2 =>
    cases f1 with
    | lt _ _ | alt _ _ | both _ _ => cases ok
    | le a b =>
      cases f2 with
      | lt _ _ | alt _ _ | both _ _ => cases ok
      | le c d =>
        change a.denote ctx ≤ b.denote ctx ∨ c.denote ctx ≤ d.denote ctx
        by_contra hnot
        have hba : b.denote ctx + 1 ≤ a.denote ctx := by omega
        have hdc : d.denote ctx + 1 ≤ c.denote ctx := by omega
        obtain ⟨ha1, ha2⟩ := encExpr32_spec a
        obtain ⟨hb1, hb2⟩ := encExpr32_spec b
        obtain ⟨hc1, hc2⟩ := encExpr32_spec c
        obtain ⟨hd1, hd2⟩ := encExpr32_spec d
        have hg : Good ctx
            (Nat.add (Nat.add (Nat.add (encExpr32 b).p (encExpr32 a).n) (Nat.add (encExpr32 d).p (encExpr32 c).n)) 2)
            (Nat.add (Nat.add (encExpr32 b).n (encExpr32 a).p) (Nat.add (encExpr32 d).n (encExpr32 c).p))
            (Nat.add (Nat.add (Nat.add (encExpr32 a).r (encExpr32 b).r) (Nat.add (encExpr32 c).r (encExpr32 d).r)) 2) := by
          refine ⟨addL (addL (addL (exprL b) (scaleL (-1) (exprL a))) (addL (exprL d) (scaleL (-1) (exprL c)))) [2], ?_, ?_, ?_⟩
          · rw [dotI_addL, dotI_addL, dotI_addL, dotI_addL, dotI_scaleL, dotI_scaleL,
                dotI_exprL, dotI_exprL, dotI_exprL, dotI_exprL]
            simp only [dotI, dotV, add_zero]; omega
          · rw [evalB_addL, evalB_addL, evalB_addL, evalB_addL, evalB_scaleL, evalB_scaleL,
                ha1, hb1, hc1, hd1]
            simp only [evalB, mul_zero, add_zero, nat_add_eq]; push_cast; ring
          · have s1 := sumAbs_scaleL (-1) (exprL a)
            have s2 := sumAbs_scaleL (-1) (exprL c)
            have s3 := sumAbs_addL (exprL b) (scaleL (-1) (exprL a))
            have s4 := sumAbs_addL (exprL d) (scaleL (-1) (exprL c))
            have s5 := sumAbs_addL (addL (exprL b) (scaleL (-1) (exprL a))) (addL (exprL d) (scaleL (-1) (exprL c)))
            have s6 := sumAbs_addL (addL (addL (exprL b) (scaleL (-1) (exprL a))) (addL (exprL d) (scaleL (-1) (exprL c)))) [2]
            simp only [Int.natAbs_neg, Int.natAbs_one, one_mul, sumAbs] at s1 s2 s6
            simp only [nat_add_eq]; omega
        exact overNat32_false hg ok

theorem uciRePair (gRule gTerm nRules : Nat) (zLD : RArray Nat)
    (c : Context) (t : RArray Formula) (p : RTree)
    (h : present c t) (ok : validRTree gRule gTerm nRules zLD p (encTree32 t) = true) : False :=
  rtreeFalse gRule gTerm nRules zLD p (encTree32_present h) ok

end Sound
end

namespace L
theorem _Z0 {v0 v1 v2 v3:ℤ}:(0≤((min (if (((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)) ((1+v2)+(2*v3))))+(-1)*((if (((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)))∨0≤ -1+(-1)*v2+(-2)*v3+((min (if (((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)) ((1+v2)+(2*v3))))):=by omega
theorem _Z1 {v0 v1 v2 v3:ℤ}:(0≤((min (if (((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)) ((1+v2)+(2*v3))))+(-1)*((if (((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)))∨0≤ -1+(-1)*v2+(-2)*v3+((min (if (((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)) ((1+v2)+(2*v3))))):=by omega
theorem _Z2 {v0:ℤ}:0≤1+(-1)*v0+2*(((v0)/2)):=by omega
theorem _Z3 {v0:ℤ}:0≤(-1)*v0+2*(((1+v0)/2)):=by omega
theorem _Z4 {v0 v1 v2:ℤ}:0≤1+((if (((v0-((v1+1)/2))-v2)≤0) then 0 else ((v0-((v1+1)/2))-v2)))+(-2)*((((if (((v0-((v1+1)/2))-v2)≤0) then 0 else ((v0-((v1+1)/2))-v2))+1)/2)):=by omega
theorem _Z5 {v0:ℤ}:0≤2*((v0+1)/2)+(-1)*v0:=by omega
theorem _Z6 {v0:ℤ}:0≤v0+(-2)*(((v0)/2)):=by omega
theorem _Z7 {v0 v1:ℤ}:(0≤1+(-1)*v0+(-1)*((min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))∨0≤1+(-1)*v0+((if (((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)))+(-1)*((min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))):=by omega
theorem _Z8 {v0 v1:ℤ}:(0≤1+(-1)*v0+(-1)*((min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))∨0≤1+(-1)*v0+((if (((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)))+(-1)*((min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))):=by omega
theorem _Z9 {v0 v1 v2:ℤ}:(0≤ -1+(-1)*v0+v1+(-1)*(((v2+1)/2))∨0≤(-1)*((if (((v1-((v2+1)/2))-v0)≤0) then 0 else ((v1-((v2+1)/2))-v0)))):=by omega
theorem _Z10 {v0 v1 v2:ℤ}:(0≤v0+(-1)*v1+(((v2+1)/2))∨0≤(-1)*v0+v1+(-1)*(((v2+1)/2))+(-1)*((if (((v1-((v2+1)/2))-v0)≤0) then 0 else ((v1-((v2+1)/2))-v0)))):=by omega
theorem _Z11 {v0 v1 v2:ℤ}:0≤1+((if ((((v0-((v1+1)/2))-v2)-0)≤0) then 0 else (((v0-((v1+1)/2))-v2)-0)))+(-2)*((((if ((((v0-((v1+1)/2))-v2)-0)≤0) then 0 else (((v0-((v1+1)/2))-v2)-0))+1)/2)):=by omega
theorem _Z12 {v0 v1 v2 v3:ℤ}:(0≤((min (if (((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)) ((0+v2)+(2*v3))))+(-1)*((if (((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)))∨0≤(-1)*v2+(-2)*v3+((min (if (((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)) ((0+v2)+(2*v3))))):=by omega
theorem _Z13 {v0 v1 v2:ℤ}:(0≤3+v0+(-1)*((max (v0+(3*1)) (max (((4*v1)+(4*1))-1) ((((2*v1)+v0)+(2*1))-v2))))∨0≤(-1)*((max (v0+(3*1)) (max (((4*v1)+(4*1))-1) ((((2*v1)+v0)+(2*1))-v2))))+((max (((4*v1)+(4*1))-1) ((((2*v1)+v0)+(2*1))-v2)))):=by omega
theorem _Z14 {v0 v1 v2:ℤ}:(0≤v0+(-1)*((max (v0+(3*0)) (max (((4*v1)+(4*0))-1) ((((2*v1)+v0)+(2*0))-v2))))∨0≤(-1)*((max (v0+(3*0)) (max (((4*v1)+(4*0))-1) ((((2*v1)+v0)+(2*0))-v2))))+((max (((4*v1)+(4*0))-1) ((((2*v1)+v0)+(2*0))-v2)))):=by omega
theorem _Z15 {v0 v1:ℤ}:0≤v0+(-1)*v1+(-2)*(((v0-v1)/2)):=by omega
theorem _Z16 {v0 v1 v2:ℤ}:(0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2)))∨0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2)))+v0+(-1)*(((1+v1)/2))+(-1)*v2):=by omega
theorem _Z17 {v0 v1:ℤ}:(0≤ -1+(-1)*v0+2*v1∨0≤(-1)*((if (((2*v1)-v0)≤0) then 0 else ((2*v1)-v0)))):=by omega
theorem _Z18 {v0 v1 v2:ℤ}:(0≤ -1+(-1)*v0+v1+(-1)*(((v2+1)/2))∨0≤(-1)*((if ((((v1-((v2+1)/2))-v0)-0)≤0) then 0 else (((v1-((v2+1)/2))-v0)-0)))):=by omega
theorem _Z19 {v0 v1 v2:ℤ}:0≤1+((max (0) (v0-(((1+v1)/2))-v2)))+(-2)*(((1+((max (0) (v0-(((1+v1)/2))-v2))))/2)):=by omega
theorem _Z20 {v0:ℤ}:(0≤ -1+(-1)*v0∨0≤(-1)*((if ((-v0)≤0) then 0 else (-v0)))):=by omega
theorem _Z21 {v0 v1:ℤ}:(0≤v0+(-2)*v1∨0≤(-1)*v0+2*v1+(-1)*((if (((2*v1)-v0)≤0) then 0 else ((2*v1)-v0)))):=by omega
theorem _Z22 {v0 v1 v2:ℤ}:(0≤v0+(-1)*v1+(((v2+1)/2))∨0≤(-1)*v0+v1+(-1)*(((v2+1)/2))+(-1)*((if ((((v1-((v2+1)/2))-v0)-0)≤0) then 0 else (((v1-((v2+1)/2))-v0)-0)))):=by omega
theorem _Z23 {v0 v1:ℤ}:(0≤(-1)*((max (0) (2*v0-v1)))∨0≤(-1)*((max (0) (2*v0-v1)))+2*v0+(-1)*v1):=by omega
theorem _Z24 {v0 v1:ℤ}:(0≤((min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))+(-1)*((((v0+(3*(1-0)))+1)/2))∨0≤ -2+(-1)*(((v1+1)/2))+((min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))):=by omega
theorem _Z25 {v0 v1:ℤ}:(0≤((min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))+(-1)*((((v0+(3*(1-1)))+1)/2))∨0≤ -1+(-1)*(((v1+1)/2))+((min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))):=by omega
theorem _Z26 {v0 v1 v2:ℤ}:(0≤3+4*v0+(-1)*((max (((4*v0)+(4*1))-1) ((((2*v0)+v1)+(2*1))-v2)))∨0≤2+v1+(-1)*v2+2*v0+(-1)*((max (((4*v0)+(4*1))-1) ((((2*v0)+v1)+(2*1))-v2)))):=by omega
theorem _Z27 {v0 v1 v2:ℤ}:(0≤ -1+4*v0+(-1)*((max (((4*v0)+(4*0))-1) ((((2*v0)+v1)+(2*0))-v2)))∨0≤v1+(-1)*v2+2*v0+(-1)*((max (((4*v0)+(4*0))-1) ((((2*v0)+v1)+(2*0))-v2)))):=by omega
theorem _Z28 {v0:ℤ}:0≤1+(-1)*v0+2*((v0/2)):=by omega
theorem _Z29 {v0 v1:ℤ}:(0≤(-1)*(((v0+1)/2))+((min ((v0+1)/2) (v1-v0)))∨0≤(-1)*v1+v0+((min ((v0+1)/2) (v1-v0)))):=by omega
theorem _Z30 {v0:ℤ}:(0≤v0∨0≤(-1)*((if ((-v0)≤0) then 0 else (-v0)))+(-1)*v0):=by omega
theorem _Z31 {v0 v1 v2 v3:ℤ}:(0≤(-1)*((max (-v0-v1) (-v2-v3)))+(-1)*v0+(-1)*v1∨0≤(-1)*((max (-v0-v1) (-v2-v3)))+(-1)*v2+(-1)*v3):=by omega
theorem _Z32 {v0:ℤ}:0≤(-1)*v0+2*(((v0+1)/2)):=by omega
theorem _Z33 {v0 v1:ℤ}:0≤v0+(-1)*v1+(-8)*(((v0-v1)/8)):=by omega
theorem _Z34 {v0 v1:ℤ}:(0≤1+(-1)*v0+(-1)*((min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))∨0≤1+(-1)*v0+((if (((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))-1)))+(-1)*((min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))):=by omega
theorem _Z35 {v0 v1 v2:ℤ}:0≤1+((if ((((v0-((v1+1)/2))-v2)-1)≤0) then 0 else (((v0-((v1+1)/2))-v2)-1)))+(-2)*((((if ((((v0-((v1+1)/2))-v2)-1)≤0) then 0 else (((v0-((v1+1)/2))-v2)-1))+1)/2)):=by omega
theorem _Z36 {v0 v1:ℤ}:0≤1+(-1)*v0+v1+2*(((v0-v1)/2)):=by omega
theorem _Z37 {v0 v1 v2:ℤ}:(0≤v0+(-1)*((max (v0+(3*0)) (max (((4*v1)+(4*0))-0) ((((2*v1)+v0)+(2*0))-v2))))∨0≤(-1)*((max (v0+(3*0)) (max (((4*v1)+(4*0))-0) ((((2*v1)+v0)+(2*0))-v2))))+((max (((4*v1)+(4*0))-0) ((((2*v1)+v0)+(2*0))-v2)))):=by omega
theorem _Z38 {v0 v1 v2:ℤ}:(0≤ -2+(-1)*v0+v1+(-1)*(((v2+1)/2))∨0≤(-1)*((if ((((v1-((v2+1)/2))-v0)-1)≤0) then 0 else (((v1-((v2+1)/2))-v0)-1)))):=by omega
theorem _Z39 {v0:ℤ}:0≤v0+(-4)*(((v0)/4)):=by omega
theorem _Z40 {v0:ℤ}:0≤v0+(-2)*((v0/2)):=by omega
theorem _Z41 {v0 v1 v2:ℤ}:(0≤1+v0+(-1)*v1+(((v2+1)/2))∨0≤ -1+(-1)*v0+v1+(-1)*(((v2+1)/2))+(-1)*((if ((((v1-((v2+1)/2))-v0)-1)≤0) then 0 else (((v1-((v2+1)/2))-v0)-1)))):=by omega
theorem _Z42 {v0 v1:ℤ}:0≤(-1)*v0+v1+4*((v0-v1)/4)+3:=by omega
theorem _Z43 {v0 v1 v2:ℤ}:(0≤4*v0+(-1)*((max (((4*v0)+(4*0))-0) ((((2*v0)+v1)+(2*0))-v2)))∨0≤v1+(-1)*v2+2*v0+(-1)*((max (((4*v0)+(4*0))-0) ((((2*v0)+v1)+(2*0))-v2)))):=by omega
theorem _Z44 {v0 v1:ℤ}:(0≤((min ((((1+v0)/2))) (v1-v0)))+(-1)*(((1+v0)/2))∨0≤((min ((((1+v0)/2))) (v1-v0)))+(-1)*v1+v0):=by omega
theorem _Z45 {v0 v1:ℤ}:(0≤ -2+v0+((min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))∨0≤(-1)*((if (((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-0)))+1)/2) (((((v1+1)/2)+1)-0)+1)))-1)))):=by omega
theorem _Z46 {v0 v1:ℤ}:(0≤((min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))+(-1)*((((v0+(3*(0-0)))+1)/2))∨0≤(-1)*(((v1+1)/2))+((min (((v0+(3*(0-0)))+1)/2) (((((v1+1)/2)+0)-0)+0)))):=by omega
theorem _Z47 {v0:ℤ}:0≤(-1)*v0+2*((v0+3*((1:ℤ)-(1:ℤ))+1)/2):=by omega
theorem _Z48 {v0:ℤ}:0≤(-1)*v0+-3+2*((v0+3*((1:ℤ)-(0:ℤ))+1)/2):=by omega
theorem _Z49 {v0 v1 v2 v3:ℤ}:(0≤(-1)*v0+(-1)*v1+(-1)*((max ((-v0)-v1) ((-v2)-v3)))∨0≤(-1)*v2+(-1)*v3+(-1)*((max ((-v0)-v1) ((-v2)-v3)))):=by omega
theorem _Z50 {v0 v1:ℤ}:0≤3+(-1)*v0+v1+4*(((v0-v1)/4)):=by omega
theorem _Z51 {v0 v1:ℤ}:0≤v0+(-1)*v1+(-4)*(((v0-v1)/4)):=by omega
theorem _Z52 {v0 v1 v2:ℤ}:(0≤ -1+(-1)*((max (4*v0+4*0-1) (2*v0+v1+2*0-v2)))+4*v0∨0≤(-1)*((max (4*v0+4*0-1) (2*v0+v1+2*0-v2)))+2*v0+v1+(-1)*v2):=by omega
theorem _Z53 {v0 v1 v2:ℤ}:(0≤3+(-1)*((max (4*v0+4*1-1) (2*v0+v1+2*1-v2)))+4*v0∨0≤2+(-1)*((max (4*v0+4*1-1) (2*v0+v1+2*1-v2)))+2*v0+v1+(-1)*v2):=by omega
theorem _Z54 {v0 v1:ℤ}:0≤1+(-1)*v0+(-1)*v1+2*(((v0+v1)/2)):=by omega
theorem _Z55 {v0:ℤ}:0≤2*(v0/2)+(-1)*v0+1:=by omega
theorem _Z56 {v0 v1 v2:ℤ}:(0≤(-1)*((max (v0+3*0) (((max (4*v1+4*0-1) (2*v1+v0+2*0-v2))))))+v0∨0≤(-1)*((max (v0+3*0) (((max (4*v1+4*0-1) (2*v1+v0+2*0-v2))))))+((max (4*v1+4*0-1) (2*v1+v0+2*0-v2)))):=by omega
theorem _Z57 {v0 v1 v2:ℤ}:(0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2-1+0)))∨0≤ -1+(-1)*((max (0) (v0-(((1+v1)/2))-v2-1+0)))+v0+(-1)*(((1+v1)/2))+(-1)*v2):=by omega
theorem _Z58 {v0 v1 v2:ℤ}:(0≤3+(-1)*((max (v0+3*1) (((max (4*v1+4*1-1) (2*v1+v0+2*1-v2))))))+v0∨0≤(-1)*((max (v0+3*1) (((max (4*v1+4*1-1) (2*v1+v0+2*1-v2))))))+((max (4*v1+4*1-1) (2*v1+v0+2*1-v2)))):=by omega
theorem _Z59 {v0:ℤ}:0≤ -3+(-1)*v0+2*((((v0+(3*(1-0)))+1)/2)):=by omega
theorem _Z60 {v0 v1 v2:ℤ}:0≤1+((if (((((v0-((v1+1)/2))-v2)-1)+0)≤0) then 0 else ((((v0-((v1+1)/2))-v2)-1)+0)))+(-2)*((((if (((((v0-((v1+1)/2))-v2)-1)+0)≤0) then 0 else ((((v0-((v1+1)/2))-v2)-1)+0))+1)/2)):=by omega
theorem _Z61 {v0:ℤ}:0≤(-1)*v0+2*((((v0+(3*(1-1)))+1)/2)):=by omega
theorem _Z62 {v0 v1:ℤ}:0≤v0+(-1)*v1+(-16)*(((v0-v1)/16)):=by omega
theorem _Z63 {v0 v1 v2:ℤ}:0≤(-1)*((if ((((v0-((v1+1)/2))-v2)-0)≤0) then 0 else (((v0-((v1+1)/2))-v2)-0)))+2*((((if ((((v0-((v1+1)/2))-v2)-0)≤0) then 0 else (((v0-((v1+1)/2))-v2)-0))+1)/2)):=by omega
theorem _Z64 {v0 v1 v2:ℤ}:0≤1+((max (0) (v0-(((1+v1)/2))-v2-1+0)))+(-2)*(((1+((max (0) (v0-(((1+v1)/2))-v2-1+0))))/2)):=by omega
theorem _Z65 {v0:ℤ}:(0≤v0∨0≤((if ((-v0)≤0) then 0 else (-v0)))+v0):=by omega
theorem _Z66 {v0:ℤ}:0≤(-1)*v0+4*((v0)/4)+3:=by omega
theorem _Z67 {v0 v1:ℤ}:0≤v0+v1+(-2)*(((v0+v1)/2)):=by omega
theorem _Z68 {v0:ℤ}:0≤(-1)*v0+-3+2*((v0+3*(1-0)+1)/2):=by omega
theorem _Z69 {v0 v1:ℤ}:0≤15+(-1)*v0+v1+16*(((v0-v1)/16)):=by omega
theorem _Z70 {v0 v1 v2:ℤ}:0≤((max (0) (v0-(((1+v1)/2))-v2))):=by omega
theorem _Z71 {v0:ℤ}:0≤1+(-1)*(((v0)/2))+2*((((((v0)/2)))/2)):=by omega
theorem _Z72 {v0:ℤ}:0≤(-1)*v0+2*((v0+3*((0:ℤ)-(0:ℤ))+1)/2):=by omega
theorem _Z73 {v0 v1 v2:ℤ}:(0≤ -2+(-1)*v0+v1+(-1)*(((v2+1)/2))∨0≤(-1)*((if (((((v1-((v2+1)/2))-v0)-1)+0)≤0) then 0 else ((((v1-((v2+1)/2))-v0)-1)+0)))):=by omega
theorem _Z74 {v0 v1 v2:ℤ}:0≤((max (0) (v0-(((1+v1)/2))-v2)))+(-1)*v0+(((1+v1)/2))+v2:=by omega
theorem _Z75 {v0 v1 v2:ℤ}:0≤ -2+(-1)*v0+v1+(-2)*v2+((max (((4*v2)+(4*1))-1) ((((2*v2)+v0)+(2*1))-v1))):=by omega
theorem _Z76 {v0:ℤ}:0≤1+v0+(-2)*(((1+v0)/2)):=by omega
theorem _Z77 {v0:ℤ}:0≤v0+(-2)*(v0/2):=by omega
theorem _Z78 {v0 v1 v2:ℤ}:(0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2-0)))∨0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2-0)))+v0+(-1)*(((1+v1)/2))+(-1)*v2):=by omega
theorem _Z79 {v0:ℤ}:0≤(((v0)/2))+(-2)*((((((v0)/2)))/2)):=by omega
theorem _Z80 {v0 v1:ℤ}:0≤v0+v1+(-2)*(((v1+v0)/2)):=by omega
theorem _Z81 {v0:ℤ}:0≤(-1)*v0+2*(((v0)/2))+1:=by omega
theorem _Z82 {v0 v1:ℤ}:0≤1+(-1)*(((v0-v1)/2))+2*((((((v0-v1)/2)))/2)):=by omega
theorem _Z83 {v0:ℤ}:0≤(-1)*v0+2*((v0+3*(1-1)+1)/2):=by omega
theorem _Z84 {v0 v1:ℤ}:(0≤(-1)*v0+((min v0 v1))∨0≤(-1)*v1+((min v0 v1))):=by omega
theorem _Z85 {v0 v1 v2:ℤ}:0≤1+((max (0) (v0-(((1+v1)/2))-v2-0)))+(-2)*(((1+((max (0) (v0-(((1+v1)/2))-v2-0))))/2)):=by omega
theorem _Z86 {v0:ℤ}:0≤1+(-1)*(((v0)/4))+2*((((((v0)/4)))/2)):=by omega
theorem _Z87 {v0:ℤ}:0≤3+(-1)*v0+4*(((v0)/4)):=by omega
theorem _Z88 {v0:ℤ}:0≤(-1)*v0+2*((((v0+(3*(0-0)))+1)/2)):=by omega
theorem _Z89 {v0 v1 v2:ℤ}:(0≤(-1)*((max (4*v0+4*0-0) (2*v0+v1+2*0-v2)))+4*v0∨0≤(-1)*((max (4*v0+4*0-0) (2*v0+v1+2*0-v2)))+2*v0+v1+(-1)*v2):=by omega
theorem _Z90 {v0 v1 v2 v3:ℤ}:(0≤(-4)*v0+v1+(-1)*((max (v1-(4*v0)) ((-v2)-(4*v3))))∨0≤(-1)*v2+(-4)*v3+(-1)*((max (v1-(4*v0)) ((-v2)-(4*v3))))):=by omega
theorem _Z91 {v0 v1 v2:ℤ}:(0≤ -1+(-1)*v0+v1+(-1)*(((v2+1)/2))∨0≤((if ((((v1-((v2+1)/2))-v0)-0)≤0) then 0 else (((v1-((v2+1)/2))-v0)-0)))):=by omega
theorem _Z92 {v0 v1:ℤ}:0≤7+(-1)*v0+v1+8*(((v0-v1)/8)):=by omega
theorem _Z93 {v0:ℤ}:(0≤ -1+v0∨0≤(-1)*((if 0<v0 then 1 else 0))):=by omega
theorem _Z94 {v0 v1 v2:ℤ}:0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2)))+2*(((1+((max (0) (v0-(((1+v1)/2))-v2))))/2)):=by omega
theorem _Z95 {v0 v1:ℤ}:(0≤ -2+v0+((min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))∨0≤((if (((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((v0+(min (((v0+(3*(1-1)))+1)/2) (((((v1+1)/2)+1)-1)+1)))-1)))):=by omega
theorem _Z96 {v0 v1:ℤ}:0≤31+(-1)*v0+v1+32*(((v0-v1)/32)):=by omega
theorem _Z97 {v0 v1:ℤ}:0≤(-1)*((min ((((1+v0)/2))) (v1-v0)))+v1+(-1)*v0:=by omega
theorem _Z98 {v0 v1 v2:ℤ}:(0≤(-1)*((max (v0+3*0) (((max (4*v1+4*0-0) (2*v1+v0+2*0-v2))))))+v0∨0≤(-1)*((max (v0+3*0) (((max (4*v1+4*0-0) (2*v1+v0+2*0-v2))))))+((max (4*v1+4*0-0) (2*v1+v0+2*0-v2)))):=by omega
theorem _Z99 {v0:ℤ}:0≤(-1)*v0+2*((v0+3*(0-0)+1)/2):=by omega
theorem _Z100 {v0:ℤ}:(0≤(-1)*v0∨0≤ -1+((if 0<v0 then 1 else 0))):=by omega
theorem _Z101 {v0 v1 v2:ℤ}:0≤(-1)*v0+v1+(-2)*v2+((max (((4*v2)+(4*0))-1) ((((2*v2)+v0)+(2*0))-v1))):=by omega
theorem _Z102 {v0 v1 v2:ℤ}:(0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2-0+0)))∨0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2-0+0)))+v0+(-1)*(((1+v1)/2))+(-1)*v2):=by omega
theorem _Z103 {v0 v1 v2:ℤ}:(0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2-1+1)))∨0≤(-1)*((max (0) (v0-(((1+v1)/2))-v2-1+1)))+v0+(-1)*(((1+v1)/2))+(-1)*v2):=by omega
theorem _Z104 {v0 v1 v2:ℤ}:(0≤1+v0+(-1)*v1+(((v2+1)/2))∨0≤ -1+(-1)*v0+v1+(-1)*(((v2+1)/2))+(-1)*((if (((((v1-((v2+1)/2))-v0)-1)+0)≤0) then 0 else ((((v1-((v2+1)/2))-v0)-1)+0)))):=by omega
theorem _Z105 {v0:ℤ}:0≤v0+(-4)*((v0/4)):=by omega
theorem _Z106 {v0 v1:ℤ}:(0≤((min (v0) (v1)))+(-1)*v0∨0≤((min (v0) (v1)))+(-1)*v1):=by omega
theorem _Z107 {v0 v1 v2 v3:ℤ}:0≤((max (-(min (v0+v1) (v2+v3))) 0))+((min (v0+v1) (v2+v3))):=by omega
theorem _Z108 {v0 v1:ℤ}:0≤v0+(-1)*v1+(-64)*(((v0-v1)/64)):=by omega
theorem _Z109 {v0 v1 v2:ℤ}:0≤1+((max (0) (v0-(((1+v1)/2))-v2-0+0)))+(-2)*(((1+((max (0) (v0-(((1+v1)/2))-v2-0+0))))/2)):=by omega
theorem _Z110 {v0 v1 v2:ℤ}:0≤1+((max (0) (v0-(((1+v1)/2))-v2-1+1)))+(-2)*(((1+((max (0) (v0-(((1+v1)/2))-v2-1+1))))/2)):=by omega
theorem _Z111 {v0 v1:ℤ}:0≤((max (0) (2*v0-v1))):=by omega
theorem _Z112 {v0 v1:ℤ}:0≤(((v0-v1)/2))+(-2)*((((((v0-v1)/2)))/2)):=by omega
theorem _Z113 {v0:ℤ}:0≤v0+(-8)*(((v0)/8)):=by omega
theorem _Z114 {v0 v1 v2:ℤ}:(0≤v0+(-1)*v1+(((v2+1)/2))∨0≤v0+(-1)*v1+(((v2+1)/2))+((if (((v1-((v2+1)/2))-v0)≤0) then 0 else ((v1-((v2+1)/2))-v0)))):=by omega
theorem _Z115 {v0 v1:ℤ}:0≤(-1)*((min ((((1+v0)/2))) (v1-v0)))+(((1+v0)/2)):=by omega
theorem _Z116 {v0 v1 v2 v3:ℤ}:(0≤(-1)*((max (v0-4*v1) (-v2-4*v3)))+v0+(-4)*v1∨0≤(-1)*((max (v0-4*v1) (-v2-4*v3)))+(-1)*v2+(-4)*v3):=by omega
theorem _L0 {v0 v1 v2:ℤ} (h:(v0=(v1+(2*v2)))):0≤(-1)*v0+v1+2*v2:=by omega
theorem _L1 {v0 v1 v2 v3:ℤ} (h:((v0+v1)=((2*v2)+v3))):0≤(-1)*v0+(-1)*v1+2*v2+v3:=by omega
theorem _L2 {v0:ℤ} (h:(v0≤1)):0≤1+(-1)*v0:=by omega
theorem _L3 {v0 v1 v2 v3:ℤ} (h:((2*v0)=(((v1+(4*(0:ℤ)))-(2*v2))-(4*v3)))):0≤2*v0+(-1)*v1+2*v2+4*v3:=by omega
theorem _L4 {v0 v1:ℤ} (h:v0=0∨v1=0):(0≤(-1)*v0∨0≤(-1)*v1):=by omega
theorem _L5 {v0 v1 v2 v3:ℤ} (h:((2*v0)=(((v1+(4*(0:ℤ)))-(2*v2))-(4*v3)))):0≤(-2)*v0+v1+(-2)*v2+(-4)*v3:=by omega
theorem _L6 {v0 v1 v2:ℤ} (h:(v0=((2*v1)+v2))):0≤v0+(-2)*v1+(-1)*v2:=by omega
theorem _L7 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+v2)+v3)-v4)-v5))):0≤v0+(-1)*v1+(-1)*v2+(-1)*v3+v4+v5:=by omega
theorem _L8 {v0 v1 v2:ℤ} (h:(v0=(v1+(2*v2)))):0≤v0+(-1)*v1+(-2)*v2:=by omega
theorem _L9 {v0 v1:ℤ} (h:(v0≤(2*v1))):0≤(-1)*v0+2*v1:=by omega
theorem _L10 {v0 v1:ℤ} (h:(((-v0)-1)≤(4*v1))):0≤1+v0+4*v1:=by omega
theorem _L11 {v0 v1:ℤ} (h:(v0=v1)):0≤v0+(-1)*v1:=by omega
theorem _L12 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:(((((v0+v1)-v2)-v3)-(((if (((v4-((v5+1)/2))-v2)≤0) then 0 else ((v4-((v5+1)/2))-v2))+1)/2))≤v6)):0≤v2+(-1)*v0+(-1)*v1+v6+v3+((((if (((v4-((v5+1)/2))-v2)≤0) then 0 else ((v4-((v5+1)/2))-v2))+1)/2)):=by omega
theorem _L13 {v0 v1 v2 v3:ℤ} (h:(1:ℤ)=1→v0=(if 0<v1 then 1 else 0)∧v2=(if 0<v3 then 1 else 0)):(0≤v1+-1∨0≤(-1)*v0):=by omega
theorem _L14 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:(((((v0+v1)-v2)-v3)-(((max 0 ((v4-((v5+1)/2))-v2))+1)/2))≤v6)):0≤(-1)*v0+(-1)*v1+v2+v3+(((1+((max (0) (v4-(((1+v5)/2))-v2))))/2))+v6:=by omega
theorem _L15 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0-(0:ℤ)-v1-(max 0 (v2-(v3+1)/2-v4-(0:ℤ))+1)/2≤v5):(0≤2*v5+(-2)*v0+1+2*v1∨0≤2*v5+(-2)*v0+1+2*v1+v2+(-1)*((v3+1)/2)+(-1)*v4):=by omega
theorem _L16 {v0 v1:ℤ} (h:(v0=v1)):0≤(-1)*v0+v1:=by omega
theorem _L17 {v0 v1 v2 v3 v4 v5:ℤ} (h:0<v0→min (max 0 (v1+min ((v1+3*((1:ℤ)-(1:ℤ))+1)/2) ((v0+1)/2+(1:ℤ)-(1:ℤ)+(1:ℤ))-1)) ((1:ℤ)+v2+2*v3)≤2*(v4+2*v5)+2*v3+v1+(1:ℤ)-(1:ℤ)-v0):(0≤(-1)*v0∨0≤2*v4+4*v5+v1+-1+(-1)*v0+(-1)*v2∨0≤2*v4+4*v5+2*v3+1+(-1)*v0+(-1)*((v1+3*((1:ℤ)-(1:ℤ))+1)/2)∨0≤2*v4+4*v5+2*v3+(-1)*v0+(-1)*((v0+1)/2)):=by omega
theorem _L18 {v0 v1 v2:ℤ} (h:(v0=(v1+(2*v2)))):0≤v1+(-1)*v0+2*v2:=by omega
theorem _L19 {v0:ℤ} (h:(v0≥(-(0:ℤ)))):0≤v0:=by omega
theorem _L20 {v0 v1 v2:ℤ} (h:(v0=((2*v1)+v2))):0≤(-1)*v0+2*v1+v2:=by omega
theorem _L21 {v0 v1 v2 v3 v4 v5:ℤ} (h:0<v0→min (max 0 (v1+min ((v1+3*((1:ℤ)-(0:ℤ))+1)/2) ((v0+1)/2+(1:ℤ)-(0:ℤ)+(1:ℤ))-1)) ((1:ℤ)+v2+2*v3)≤2*(v4+2*v5)+2*v3+v1+(1:ℤ)-(0:ℤ)-v0):(0≤(-1)*v0∨0≤2*v4+4*v5+v1+(-1)*v0+(-1)*v2∨0≤2*v4+4*v5+2*v3+2+(-1)*v0+(-1)*((v1+3*((1:ℤ)-(0:ℤ))+1)/2)∨0≤2*v4+4*v5+2*v3+(-1)*v0+(-1)*((v0+1)/2)):=by omega
theorem _L22 {v0 v1 v2 v3 v4 v5:ℤ} (h:2*v0=v1+2*v2-v3-2*v4-4*v5):0≤2*v0+(-1)*v1+(-2)*v2+v3+2*v4+4*v5:=by omega
theorem _L23 {v0 v1:ℤ} (h:(((2*((v0+1)/2))-(2*(0:ℤ)))≤v1)):0≤(-2)*(((1+v0)/2))+v1:=by omega
theorem _L24 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+(2*v2))+v3)-v4)-(2*v5)))):0≤(-1)*v0+v1+2*v2+v3+(-1)*v4+(-2)*v5:=by omega
theorem _L25 {v0 v1 v2 v3 v4 v5:ℤ} (h:((v0>0) → ((min (if (((v1+(min (((v1+(3*((1:ℤ)-(0:ℤ))))+1)/2) (((((v0+1)/2)+(1:ℤ))-(0:ℤ))+(1:ℤ))))-1)≤0) then 0 else ((v1+(min (((v1+(3*((1:ℤ)-(0:ℤ))))+1)/2) (((((v0+1)/2)+(1:ℤ))-(0:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+v2)+(2*v3)))≤((((((2*(v4+(2*v5)))+(2*v3))+v1)+(1:ℤ))-(0:ℤ))-v0)))):(0≤(-1)*v0∨0≤1+v1+(-1)*v0+2*v4+4*v5+2*v3+(-1)*((min (if (((v1+(min (((v1+(3*(1-0)))+1)/2) (((((v0+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((v1+(min (((v1+(3*(1-0)))+1)/2) (((((v0+1)/2)+1)-0)+1)))-1)) ((1+v2)+(2*v3))))):=by omega
theorem _L26 {v0 v1 v2 v3 v4 v5:ℤ} (h:((v0>0) → ((min (if (((v1+(min (((v1+(3*((1:ℤ)-(1:ℤ))))+1)/2) (((((v0+1)/2)+(1:ℤ))-(1:ℤ))+(1:ℤ))))-1)≤0) then 0 else ((v1+(min (((v1+(3*((1:ℤ)-(1:ℤ))))+1)/2) (((((v0+1)/2)+(1:ℤ))-(1:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+v2)+(2*v3)))≤((((((2*(v4+(2*v5)))+(2*v3))+v1)+(1:ℤ))-(1:ℤ))-v0)))):(0≤(-1)*v0∨0≤v1+(-1)*v0+2*v4+4*v5+2*v3+(-1)*((min (if (((v1+(min (((v1+(3*(1-1)))+1)/2) (((((v0+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((v1+(min (((v1+(3*(1-1)))+1)/2) (((((v0+1)/2)+1)-1)+1)))-1)) ((1+v2)+(2*v3))))):=by omega
theorem _L27 {v0 v1:ℤ} (h:v0=max 0 (-v1)):(0≤(-1)*v0∨0≤(-1)*v0+(-1)*v1):=by omega
theorem _L28 {v0:ℤ} (h:0≤v0+(0:ℤ)):0≤v0:=by omega
theorem _L29 {v0 v1:ℤ} (h:(((v0-v1)%2)=0)):0≤(-1)*v0+v1+2*(((v0-v1)/2)):=by omega
theorem _L30 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+(2*v2))+v3)-v4)-(2*v5)))):0≤v0+(-1)*v1+(-2)*v2+(-1)*v3+v4+2*v5:=by omega
theorem _L31 {v0 v1 v2 v3:ℤ} (h:((v0+v1)=((2*v2)+v3))):0≤v0+v1+(-2)*v2+(-1)*v3:=by omega
theorem _L32 {v0 v1 v2 v3:ℤ} (h:(1:ℤ)=1→v0=(if 0<v1 then 1 else 0)∧v2=(if 0<v3 then 1 else 0)):(0≤(-1)*v3∨0≤v2+-1):=by omega
theorem _L33 {v0 v1 v2 v3:ℤ} (h:(1:ℤ)=1→v0=(if 0<v1 then 1 else 0)∧v2=(if 0<v3 then 1 else 0)):(0≤v3+-1∨0≤(-1)*v2):=by omega
theorem _L34 {v0:ℤ} (h:v0≤1):0≤(-1)*v0+1:=by omega
theorem _L35 {v0 v1 v2 v3 v4 v5:ℤ} (h:((2*v0)=((((v1+(2*v2))-v3)-(2*v4))-(4*v5)))):0≤2*v0+(-1)*v1+(-2)*v2+v3+2*v4+4*v5:=by omega
theorem _L36 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+v2)+v3)-v4)-v5))):0≤(-1)*v0+v1+v2+v3+(-1)*v4+(-1)*v5:=by omega
theorem _L37 {v0 v1 v2 v3:ℤ} (h:(1:ℤ)=1→v0=(if 0<v1 then 1 else 0)∧v2=(if 0<v3 then 1 else 0)):(0≤(-1)*v1∨0≤v0+-1):=by omega
theorem _L38 {v0 v1 v2 v3 v4 v5:ℤ} (h:((2*v0)=((((v1+(2*v2))-v3)-(2*v4))-(4*v5)))):0≤(-2)*v0+v1+2*v2+(-1)*v3+(-2)*v4+(-4)*v5:=by omega
theorem _L39 {v0:ℤ} (h:(v0≥(-(1:ℤ)))):0≤1+v0:=by omega
theorem _L40 {v0 v1 v2 v3 v4 v5:ℤ} (h:((((v0-(0:ℤ))-v1)-(((if ((((v2-((v3+1)/2))-v4)-(0:ℤ))≤0) then 0 else (((v2-((v3+1)/2))-v4)-(0:ℤ)))+1)/2))≤v5)):0≤(-1)*v0+v1+v5+((((if ((((v2-((v3+1)/2))-v4)-0)≤0) then 0 else (((v2-((v3+1)/2))-v4)-0))+1)/2)):=by omega
theorem _L41 {v0 v1:ℤ} (h:v0≤v1):0≤v1+(-1)*v0:=by omega
theorem _L42 {v0 v1 v2 v3:ℤ} (h:v0+2*min v1 v2≤v3):(0≤v3+(-1)*v0+(-2)*v1∨0≤v3+(-1)*v0+(-2)*v2):=by omega
theorem _L43 {v0 v1:ℤ} (h:(v0=(if ((-v1)≤0) then 0 else (-v1)))):0≤(-1)*v0+((if ((-v1)≤0) then 0 else (-v1))):=by omega
theorem _L44 {v0 v1 v2 v3:ℤ} (h:v0=max (v1+3*(1:ℤ)) (max (4*v2+4*(1:ℤ)-(1:ℤ)) (2*v2+v1+2*(1:ℤ)-v3))):(0≤v1+3+(-1)*v0∨0≤3+4*v2+(-1)*v0∨0≤v1+(-1)*v3+2+2*v2+(-1)*v0):=by omega
theorem _L45 {v0 v1 v2 v3 v4 v5:ℤ} (h:2*v0=v1+2*v2-v3-2*v4-4*v5):0≤(-2)*v0+v1+2*v2+(-1)*v3+(-2)*v4+(-4)*v5:=by omega
theorem _L46 {v0 v1:ℤ} (h:(((v0-v1)%8)=0)):0≤(-1)*v0+v1+8*(((v0-v1)/8)):=by omega
theorem _L47 {v0 v1 v2:ℤ} (h:v0=2*v1+v2):0≤(-1)*v0+2*v1+v2:=by omega
theorem _L48 {v0 v1:ℤ} (h:(((2*((v0+1)/2))-(2*(1:ℤ)))≤v1)):0≤2+(-2)*(((1+v0)/2))+v1:=by omega
theorem _L49 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0-(1:ℤ)-v1-(max 0 (v2-(v3+1)/2-v4-(1:ℤ))+1)/2≤v5):(0≤2*v5+(-2)*v0+3+2*v1∨0≤2*v5+(-2)*v0+2+2*v1+v2+(-1)*((v3+1)/2)+(-1)*v4):=by omega
theorem _L50 {v0:ℤ} (h:v0%2=0):0≤(-1)*v0+2*((v0)/2):=by omega
theorem _L51 {v0 v1 v2 v3:ℤ} (h:v0=max (v1+3*(0:ℤ)) (max (4*v2+4*(0:ℤ)-(1:ℤ)) (2*v2+v1+2*(0:ℤ)-v3))):(0≤v1+(-1)*v0∨0≤ -1+4*v2+(-1)*v0∨0≤v1+(-1)*v3+2*v2+(-1)*v0):=by omega
theorem _L52 {v0 v1 v2 v3 v4 v5:ℤ} (h:0<v0→min (max 0 (v1+min ((v1+3*((1:ℤ)-(0:ℤ))+1)/2) ((v0+1)/2+(1:ℤ)-(0:ℤ)+(1:ℤ))-1)) ((1:ℤ)+v2+2*v3)≤2*(v4+2*v5)+2*v3+v1+(1:ℤ)-(0:ℤ)-v0):(0≤(-1)*v0∨0≤2*v4+4*v5+v1+(-1)*v0+(-1)*v2∨0≤2*v4+4*v5+2*v3+2+(-1)*v0+(-1)*((v1+3*(1-0)+1)/2)∨0≤2*v4+4*v5+2*v3+(-1)*v0+(-1)*((v0+1)/2)):=by omega
theorem _L53 {v0:ℤ} (h:v0%2=0):0≤v0+(-2)*((v0)/2):=by omega
theorem _L54 {v0 v1:ℤ} (h:(((v0≥v1)∨(v0≥0))∧((v1≥v0)∨(v1≥0))∧((v0≤0)∨(v1≤0)))):(0≤v1+(-1)*v0∨0≤v1):=by omega
theorem _L55 {v0 v1 v2:ℤ} (h:(((v0≥v1)∨(v0≥v2))∧((v1≥v0)∨(v1≥v2))∧((v2≥v0)∨(v2≥v1)))):(0≤v0+(-1)*v1∨0≤v0+(-1)*v2):=by omega
theorem _L56 {v0 v1:ℤ} (h:(((v0≥v1)∨(v0≥0))∧((v1≥v0)∨(v1≥0))∧((v0≤0)∨(v1≤0)))):(0≤(-1)*v0∨0≤(-1)*v1):=by omega
theorem _L57 {v0 v1 v2 v3 v4:ℤ} (h:(((2*v0)≥(2*(v1+v2))) ∨ ((2*v0)≥(2*(v3+v4))))):(0≤(-1)*v1+(-1)*v2+v0∨0≤(-1)*v3+(-1)*v4+v0):=by omega
theorem _L58 {v0:ℤ} (h:((v0%2)=0)):0≤(-1)*v0+2*(((v0)/2)):=by omega
theorem _L59 {v0 v1:ℤ} (h:0≤v0+v1+3*(0:ℤ)):0≤v0+v1:=by omega
theorem _L60 {v0 v1:ℤ} (h:(v0≤(2*v1))):0≤2*v1+(-1)*v0:=by omega
theorem _L61 {v0 v1 v2 v3 v4 v5:ℤ} (h:((2*v0)=((((v1+(2*v2))-v3)-(2*v4))-(4*v5)))):0≤2*v4+(-1)*v1+(-2)*v2+v3+4*v5+2*v0:=by omega
theorem _L62 {v0 v1:ℤ} (h:((v0=0) ∨ (v1=0))):(0≤(-1)*v0∨0≤(-1)*v1):=by omega
theorem _L63 {v0 v1 v2:ℤ} (h:(v0≤((2*v1)-v2))):0≤(-1)*v0+2*v1+(-1)*v2:=by omega
theorem _L64 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:((v0>0)→((v0≤(max ((-v1)-v2) ((-v3)-v4)))∧((4*v0)≤(max (v5-(4*v1)) ((-v6)-(4*v4))))))):(0≤(-1)*v0∨0≤(-1)*v0+((max (-v1-v2) (-v3-v4)))):=by omega
theorem _L65 {v0 v1 v2 v3 v4 v5:ℤ} (h:0<v0→min (max 0 (v1+min ((v1+3*((0:ℤ)-(0:ℤ))+1)/2) ((v0+1)/2+(0:ℤ)-(0:ℤ)+(0:ℤ))-1)) ((0:ℤ)+v2+2*v3)≤2*(v4+2*v5)+2*v3+v1+(0:ℤ)-(0:ℤ)-v0):(0≤(-1)*v0∨0≤2*v4+4*v5+v1+(-1)*v0+(-1)*v2∨0≤2*v4+4*v5+2*v3+1+(-1)*v0+(-1)*((v1+3*((0:ℤ)-(0:ℤ))+1)/2)∨0≤2*v4+4*v5+2*v3+(-1)*v0+(-1)*((v0+1)/2)+1):=by omega
theorem _L66 {v0 v1 v2:ℤ} (h:(v0≤((if (((2*v1)-v2)≤0) then 0 else ((2*v1)-v2))+(2*(0:ℤ))))):0≤(-1)*v0+((if (((2*v1)-v2)≤0) then 0 else ((2*v1)-v2))):=by omega
theorem _L67 {v0 v1:ℤ} (h:(v0+v1)%2=0):0≤(-1)*v0+(-1)*v1+2*((v0+v1)/2):=by omega
theorem _L68 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:0≤6*v0-4*v1-2*v2+v3+11*v4-4*v5-v3%2+28*(0:ℤ)-6*(0:ℤ)+3*v6):0≤6*v0+(-4)*v1+(-2)*v2+2*(((v3)/2))+11*v4+(-4)*v5+3*v6:=by omega
theorem _L69 {v0 v1:ℤ} (h:-v0-1+(1:ℤ)≤4*v1):0≤v0+4*v1:=by omega
theorem _L70 {v0 v1 v2 v3:ℤ} (h:(((v0-v1)<((v1+1)/2)) → ((((v0-v1)-(0:ℤ))-v2)=(2*v3)))):(0≤v0+(-1)*v1+(-1)*(((v1+1)/2))∨0≤(-1)*v2+v0+(-1)*v1+(-2)*v3):=by omega
theorem _L71 {v0 v1:ℤ} (h:(v0≤v1)):0≤(-1)*v0+v1:=by omega
theorem _L72 {v0 v1 v2:ℤ} (h:(v0≤((max 0 ((2*v1)-v2))+(2*(0:ℤ))))):0≤(-1)*v0+((max (0) (2*v1-v2))):=by omega
theorem _L73 {v0:ℤ} (h:((v0%4)=0)):0≤(-1)*v0+4*(((v0)/4)):=by omega
theorem _L74 {v0 v1 v2 v3 v4:ℤ} (h:((((v0-v1)-v2)-(v3%2))≤v4)):0≤(-1)*v0+v1+v2+v3+(-2)*(((v3)/2))+v4:=by omega
theorem _L75 {v0 v1 v2 v3 v4 v5 v6 v7:ℤ} (h:((((((2*v0)+v1)-v2)-(2*v3))≥((((-v4)-v5)+(2*v6))-(2*v3))) ∨ (((((2*v0)+v1)-v2)-(2*v3))≥(2*v7)))):(0≤v5+v4+(-2)*v6+(-1)*v2+2*v0+v1∨0≤(-1)*v2+2*v0+(-2)*v3+v1+(-2)*v7):=by omega
theorem _L76 {v0 v1 v2 v3:ℤ} (h:((2*v0)=(((v1+(4*(1:ℤ)))-(2*v2))-(4*v3)))):0≤ -4+2*v0+(-1)*v1+2*v2+4*v3:=by omega
theorem _L77 {v0 v1 v2:ℤ} (h:(v0=((2*v1)+v2))):0≤(-1)*v0+v2+2*v1:=by omega
theorem _L78 {v0 v1 v2 v3:ℤ} (h:(v0=(max (v1+(3*(0:ℤ))) (max (((4*v2)+(4*(0:ℤ)))-(1:ℤ)) ((((2*v2)+v1)+(2*(0:ℤ)))-v3))))):0≤(-1)*v0+((max (v1+(3*0)) (max (((4*v2)+(4*0))-1) ((((2*v2)+v1)+(2*0))-v3)))):=by omega
theorem _L79 {v0 v1 v2 v3:ℤ} (h:(v0=(max (v1+(3*(1:ℤ))) (max (((4*v2)+(4*(1:ℤ)))-(1:ℤ)) ((((2*v2)+v1)+(2*(1:ℤ)))-v3))))):0≤(-1)*v0+((max (v1+(3*1)) (max (((4*v2)+(4*1))-1) ((((2*v2)+v1)+(2*1))-v3)))):=by omega
theorem _L80 {v0 v1 v2:ℤ} (h:v0≤max 0 (2*v1-v2)+2*(0:ℤ)):(0≤(-1)*v0∨0≤(-1)*v0+2*v1+(-1)*v2):=by omega
theorem _L81 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+(2*v2))+v3)-v4)-(2*v5)))):0≤(-1)*v4+v1+2*v2+(-2)*v5+v3+(-1)*v0:=by omega
theorem _L82 {v0 v1 v2 v3:ℤ} (h:v0-v1<(v1+1)/2→v0-v1-(1:ℤ)-v2=2*v3):(0≤v0+(-1)*v1+(-1)*((v1+1)/2)∨0≤v0+(-1)*v1+-1+(-1)*v2+(-2)*v3):=by omega
theorem _L83 {v0 v1 v2:ℤ} (h:(((v0≥v1)∨(v0≥v2))∧((v1≥v0)∨(v1≥v2))∧((v2≥v0)∨(v2≥v1)))):(0≤v2+(-1)*v0∨0≤v2+(-1)*v1):=by omega
theorem _L84 {v0 v1:ℤ} (h:(v0+v1)%2=0):0≤v0+v1+(-2)*((v0+v1)/2):=by omega
theorem _L85 {v0 v1 v2 v3:ℤ} (h:v0+v1=2*v2+v3):0≤v0+v1+(-2)*v2+(-1)*v3:=by omega
theorem _L86 {v0 v1 v2:ℤ} (h:(v0=(v1+(2*v2)))):0≤(-1)*v1+v0+(-2)*v2:=by omega
theorem _L87 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:(((((((((((6*v0)-(4*v1))-(2*v2))+v3)+(11*v4))-(4*v5))-(v3%2))+(28*(0:ℤ)))-(6*(0:ℤ)))+(3*v6))≥0)):0≤(-4)*v5+6*v0+(-4)*v1+11*v4+(-2)*v2+3*v6+2*((v3/2)):=by omega
theorem _L88 {v0 v1 v2 v3:ℤ} (h:2*v0=v1+4*(0:ℤ)-2*v2-4*v3):0≤(-2)*v0+v1+(-2)*v2+(-4)*v3:=by omega
theorem _L89 {v0 v1 v2 v3 v4 v5:ℤ} (h:0<v0→min (max 0 (v1+min ((v1+3*((1:ℤ)-(1:ℤ))+1)/2) ((v0+1)/2+(1:ℤ)-(1:ℤ)+(1:ℤ))-1)) ((1:ℤ)+v2+2*v3)≤2*(v4+2*v5)+2*v3+v1+(1:ℤ)-(1:ℤ)-v0):(0≤(-1)*v0∨0≤2*v4+4*v5+v1+-1+(-1)*v0+(-1)*v2∨0≤2*v4+4*v5+2*v3+1+(-1)*v0+(-1)*((v1+3*(1-1)+1)/2)∨0≤2*v4+4*v5+2*v3+(-1)*v0+(-1)*((v0+1)/2)):=by omega
theorem _L90 {v0 v1 v2 v3 v4 v5:ℤ} (h:((v0>0) → ((min (if (((v1+(min (((v1+(3*((0:ℤ)-(0:ℤ))))+1)/2) (((((v0+1)/2)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)≤0) then 0 else ((v1+(min (((v1+(3*((0:ℤ)-(0:ℤ))))+1)/2) (((((v0+1)/2)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+v2)+(2*v3)))≤((((((2*(v4+(2*v5)))+(2*v3))+v1)+(0:ℤ))-(0:ℤ))-v0)))):(0≤(-1)*v0∨0≤v1+(-1)*v0+2*v4+4*v5+2*v3+(-1)*((min (if (((v1+(min (((v1+(3*(0-0)))+1)/2) (((((v0+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((v1+(min (((v1+(3*(0-0)))+1)/2) (((((v0+1)/2)+0)-0)+0)))-1)) ((0+v2)+(2*v3))))):=by omega
theorem _L91 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0-v1-v2+v3-v4-v3%2≤v5):0≤v5+(-1)*v0+v1+v2+v4+(-2)*(v3/2):=by omega
theorem _L92 {v0 v1 v2 v3 v4 v5:ℤ} (h:((((v0-(1:ℤ))-v1)-(((if ((((v2-((v3+1)/2))-v4)-(1:ℤ))≤0) then 0 else (((v2-((v3+1)/2))-v4)-(1:ℤ)))+1)/2))≤v5)):0≤1+(-1)*v0+v1+v5+((((if ((((v2-((v3+1)/2))-v4)-1)≤0) then 0 else (((v2-((v3+1)/2))-v4)-1))+1)/2)):=by omega
theorem _L93 {v0 v1 v2 v3:ℤ} (h:(((v0-v1)<((v1+1)/2))→((((v0-v1)-(0:ℤ))-v2)=(2*v3)))):(0≤v0+(-1)*v1+(-1)*(((1+v1)/2))∨0≤v0+(-1)*v1+(-1)*v2+(-2)*v3):=by omega
theorem _L94 {v0 v1:ℤ} (h:v0%2=v1):0≤v0+(-1)*v1+(-2)*(v0/2):=by omega
theorem _L95 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+v2)+v3)-v4)-v5))):0≤v4+(-1)*v1+(-1)*v2+v5+(-1)*v3+v0:=by omega
theorem _L96 {v0 v1:ℤ} (h:(v0≥((2*((v1+1)/2))-(2*(0:ℤ))))):0≤v0+(-2)*(((v1+1)/2)):=by omega
theorem _L97 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+(2*v2))+v3)-v4)-(2*v5)))):0≤v4+(-1)*v1+(-2)*v2+2*v5+(-1)*v3+v0:=by omega
theorem _L98 {v0 v1 v2:ℤ} (h:(v0=((2*v1)+v2))):0≤v0+(-1)*v2+(-2)*v1:=by omega
theorem _L99 {v0 v1 v2 v3 v4 v5:ℤ} (h:(((v0-v1)≥(2*(v2+v3))) ∨ ((v0-v1)≥(2*(v4+v5))))):(0≤(-2)*v2+(-2)*v3+(-1)*v1+v0∨0≤(-1)*v1+(-2)*v4+(-2)*v5+v0):=by omega
theorem _L100 {v0 v1:ℤ} (h:0≤v0+v1+3*(1:ℤ)):0≤v0+v1+3:=by omega
theorem _L101 {v0 v1:ℤ} (h:v0%2=v1):0≤(-1)*v0+v1+2*(v0/2):=by omega
theorem _L102 {v0 v1 v2 v3 v4 v5:ℤ} (h:((((v0-v1)≥(2*(v2+v3)))∨((v0-v1)≥(2*(v4+v5))))∧(((2*(v2+v3))≥(v0-v1))∨((2*(v2+v3))≥(2*(v4+v5))))∧(((2*(v4+v5))≥(v0-v1))∨((2*(v4+v5))≥(2*(v2+v3)))))):(0≤v0+(-1)*v1+(-2)*v2+(-2)*v3∨0≤v0+(-1)*v1+(-2)*v4+(-2)*v5):=by omega
theorem _L103 {v0 v1:ℤ} (h:(((v0-v1)%4)=0)):0≤(-1)*v0+v1+4*(((v0-v1)/4)):=by omega
theorem _L104 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:v0+v1-v2-v3-(max 0 (v4-(v5+1)/2-v2)+1)/2≤v6):(0≤2*v6+(-2)*v0+(-2)*v1+2*v2+2*v3+1∨0≤2*v6+(-2)*v0+(-2)*v1+v2+2*v3+1+v4+(-1)*((v5+1)/2)):=by omega
theorem _L105 {v0 v1 v2:ℤ} (h:(((v0-v1)-((v0-v1)%2))≤v2)):0≤(-2)*(((v0-v1)/2))+v2:=by omega
theorem _L106 {v0 v1 v2 v3:ℤ} (h:((v0>0)→(((v1+(1:ℤ))-(1:ℤ))≤(v2+(2*v3))))):(0≤(-1)*v0∨0≤(-1)*v1+v2+2*v3):=by omega
theorem _L107 {v0 v1 v2 v3:ℤ} (h:(1:ℤ)=1→(0:ℤ)=0→v0=0→v1≤v2∨2*v1≤v3):(0≤v0+-1∨0≤(-1)*v0+-1∨0≤(-1)*v1+v2∨0≤(-2)*v1+v3):=by omega
theorem _L108 {v0 v1:ℤ} (h:((v0≥v1) ∨ (v0≥0))):(0≤v0+(-1)*v1∨0≤v0):=by omega
theorem _L109 {v0 v1 v2:ℤ} (h:0<v0→v1=2*v0-v2):(0≤(-1)*v0∨0≤(-2)*v0+v2+v1):=by omega
theorem _L110 {v0 v1:ℤ} (h:((((-v0)-1)+(1:ℤ))≤(4*v1))):0≤4*v1+v0:=by omega
theorem _L111 {v0 v1 v2 v3:ℤ} (h:(((v0-v1)<((v1+1)/2)) → ((((v0-v1)-(1:ℤ))-v2)=(2*v3)))):(0≤v0+(-1)*v1+(-1)*(((v1+1)/2))∨0≤ -1+(-1)*v2+v0+(-1)*v1+(-2)*v3):=by omega
theorem _L112 {v0 v1:ℤ} (h:(((v0+v1)+(3*(0:ℤ)))≥0)):0≤v0+v1:=by omega
theorem _L113 {v0:ℤ} (h:((v0+(0:ℤ))≥0)):0≤v0:=by omega
theorem _L114 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0=v1+2*v2+v3-v4-2*v5):0≤v0+(-1)*v1+(-2)*v2+(-1)*v3+v4+2*v5:=by omega
theorem _L115 {v0 v1 v2 v3:ℤ} (h:((2*v0)=(((v1+(4*(0:ℤ)))-(2*v2))-(4*v3)))):0≤(-2)*v2+v1+(-4)*v3+(-2)*v0:=by omega
theorem _L116 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:(((((v0+v1)-v2)-v3)-(((max 0 ((((v4-((v5+1)/2))-v2)-(1:ℤ))+(0:ℤ)))+1)/2))≤v6)):0≤(-1)*v0+(-1)*v1+v2+v3+(((1+((max (0) (v4-(((1+v5)/2))-v2-1+0))))/2))+v6:=by omega
theorem _L117 {v0 v1 v2 v3:ℤ} (h:min ((v0+1)/2) (v1-v0)-(0:ℤ)≤v2+2*v3):(0≤(-1)*((v0+1)/2)+v2+2*v3∨0≤(-1)*v1+v0+v2+2*v3):=by omega
theorem _L118 {v0 v1 v2 v3 v4 v5:ℤ} (h:((2*v0)=((((v1+(2*v2))-v3)-(2*v4))-(4*v5)))):0≤(-2)*v4+v1+2*v2+(-1)*v3+(-4)*v5+(-2)*v0:=by omega
theorem _L119 {v0 v1:ℤ} (h:(((v0≥v1)∨(v0≥0))∧((v1≥v0)∨(v1≥0))∧((v0≤0)∨(v1≤0)))):(0≤v0+(-1)*v1∨0≤v0):=by omega
theorem _L120 {v0 v1:ℤ} (h:((v0=0)∨(v1=0))):(0≤(-1)*v0∨0≤(-1)*v1):=by omega
theorem _L121 {v0:ℤ} (h:((v0%2)=0)):0≤(-1)*v0+2*((v0/2)):=by omega
theorem _L122 {v0 v1 v2 v3:ℤ} (h:((2*v0)=(((v1+(4*(1:ℤ)))-(2*v2))-(4*v3)))):0≤4+(-2)*v0+v1+(-2)*v2+(-4)*v3:=by omega
theorem _L123 {v0 v1 v2:ℤ} (h:4*((v0-v1)/4)≤v2):0≤v2+(-4)*((v0-v1)/4):=by omega
theorem _L124 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0=v1+v2+v3-v4-v5):0≤(-1)*v0+v1+v2+v3+(-1)*v4+(-1)*v5:=by omega
theorem _L125 {v0 v1 v2 v3:ℤ} (h:((2*v0)=(((v1+(4*(0:ℤ)))-(2*v2))-(4*v3)))):0≤2*v2+(-1)*v1+4*v3+2*v0:=by omega
theorem _L126 {v0 v1:ℤ} (h:((v0≤0) ∨ (v1≤0))):(0≤(-1)*v0∨0≤(-1)*v1):=by omega
theorem _L127 {v0 v1 v2:ℤ} (h:(1:ℤ)=1→v0=0∨0<v1→v1+1≤v2+2*(1:ℤ)):(0≤(-1)*v1∨0≤(-1)*v1+v2+1):=by omega
theorem _L128 {v0 v1 v2 v3:ℤ} (h:(v0=(max (v1+(3*(0:ℤ))) (max (((4*v2)+(4*(0:ℤ)))-(1:ℤ)) ((((2*v2)+v1)+(2*(0:ℤ)))-v3))))):0≤(-1)*v0+((max (v1+3*0) (((max (4*v2+4*0-1) (2*v2+v1+2*0-v3)))))):=by omega
theorem _L129 {v0 v1 v2:ℤ} (h:((v0≥v1) ∨ (v0≥v2))):(0≤v0+(-1)*v1∨0≤(-1)*v2+v0):=by omega
theorem _L130 {v0 v1 v2 v3:ℤ} (h:v0=max (v1+3*(0:ℤ)) (max (4*v2+4*(0:ℤ)-(0:ℤ)) (2*v2+v1+2*(0:ℤ)-v3))):(0≤v1+(-1)*v0∨0≤4*v2+(-1)*v0∨0≤v1+(-1)*v3+2*v2+(-1)*v0):=by omega
theorem _L131 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0=v1+v2+v3-v4-v5):0≤v0+(-1)*v1+(-1)*v2+(-1)*v3+v4+v5:=by omega
theorem _L132 {v0 v1:ℤ} (h:((((-v0)-1)+(1:ℤ))≤(4*v1))):0≤v0+4*v1:=by omega
theorem _L133 {v0 v1 v2 v3 v4 v5:ℤ} (h:0<v0→min (max 0 (v1+min ((v1+3*((0:ℤ)-(0:ℤ))+1)/2) ((v0+1)/2+(0:ℤ)-(0:ℤ)+(0:ℤ))-1)) ((0:ℤ)+v2+2*v3)≤2*(v4+2*v5)+2*v3+v1+(0:ℤ)-(0:ℤ)-v0):(0≤(-1)*v0∨0≤2*v4+4*v5+v1+(-1)*v0+(-1)*v2∨0≤2*v4+4*v5+2*v3+1+(-1)*v0+(-1)*((v1+3*(0-0)+1)/2)∨0≤2*v4+4*v5+2*v3+(-1)*v0+(-1)*((v0+1)/2)+1):=by omega
theorem _L134 {v0 v1 v2 v3 v4 v5:ℤ} (h:(v0=((((v1+v2)+v3)-v4)-v5))):0≤(-1)*v4+v1+v2+(-1)*v5+v3+(-1)*v0:=by omega
theorem _L135 {v0 v1 v2 v3:ℤ} (h:(v0=(max (v1+(3*(1:ℤ))) (max (((4*v2)+(4*(1:ℤ)))-(1:ℤ)) ((((2*v2)+v1)+(2*(1:ℤ)))-v3))))):0≤(-1)*v0+((max (v1+3*1) (((max (4*v2+4*1-1) (2*v2+v1+2*1-v3)))))):=by omega
theorem _L136 {v0 v1:ℤ} (h:(((v0+v1)+(3*(0:ℤ)))≥0)):0≤v1+v0:=by omega
theorem _L137 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:v0+v1-v2-v3-(max 0 (v4-(v5+1)/2-v2-(1:ℤ)+(0:ℤ))+1)/2≤v6):(0≤2*v6+(-2)*v0+(-2)*v1+2*v2+2*v3+1∨0≤2*v6+(-2)*v0+(-2)*v1+v2+2*v3+v4+(-1)*((v5+1)/2)):=by omega
theorem _L138 {v0 v1 v2:ℤ} (h:((v0≥v1) ∨ (v0≥v2))):(0≤v0+(-1)*v1∨0≤v0+(-1)*v2):=by omega
theorem _L139 {v0 v1:ℤ} (h:(((v0+v1)%2)=0)):0≤(-1)*v0+(-1)*v1+2*(((v0+v1)/2)):=by omega
theorem _L140 {v0 v1 v2:ℤ} (h:v0=v1+2*v2):0≤v0+(-1)*v1+(-2)*v2:=by omega
theorem _L141 {v0 v1 v2 v3:ℤ} (h:v0-v1<(v1+1)/2→v0-v1-(0:ℤ)-v2=2*v3):(0≤v0+(-1)*v1+(-1)*((v1+1)/2)∨0≤v0+(-1)*v1+(-1)*v2+(-2)*v3):=by omega
theorem _L142 {v0 v1 v2 v3:ℤ} (h:(v0=(max (v1+(3*(0:ℤ))) (max (((4*v2)+(4*(0:ℤ)))-(0:ℤ)) ((((2*v2)+v1)+(2*(0:ℤ)))-v3))))):0≤(-1)*v0+((max (v1+(3*0)) (max (((4*v2)+(4*0))-0) ((((2*v2)+v1)+(2*0))-v3)))):=by omega
theorem _L143 {v0 v1:ℤ} (h:(v0≥((2*((v1+1)/2))-(2*(1:ℤ))))):0≤2+v0+(-2)*(((v1+1)/2)):=by omega
theorem _L144 {v0 v1:ℤ} (h:(v0-v1)%32=0):0≤v0+(-1)*v1+(-32)*((v0-v1)/32):=by omega
theorem _L145 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0=v1+2*v2+v3-v4-2*v5):0≤(-1)*v0+v1+2*v2+v3+(-1)*v4+(-2)*v5:=by omega
theorem _L146 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:0<v0→v0≤max (-(v1+v2)) (-(v3+v4))∧4*v0≤max (v5-4*v1) (-v6-4*v4)):(0≤(-1)*v0∨0≤(-1)*v0+(-1)*v1+(-1)*v2∨0≤(-1)*v0+(-1)*v3+(-1)*v4):=by omega
theorem _L147 {v0 v1 v2 v3:ℤ} (h:(((v0-v1)<((v1+1)/2))→((((v0-v1)-(1:ℤ))-v2)=(2*v3)))):(0≤v0+(-1)*v1+(-1)*(((1+v1)/2))∨0≤ -1+v0+(-1)*v1+(-1)*v2+(-2)*v3):=by omega
theorem _L148 {v0 v1 v2 v3 v4:ℤ} (h:v0-v1-v2+4*(v3/4)≤v4):0≤v4+(-1)*v0+v1+v2+(-4)*((v3)/4):=by omega
theorem _L149 {v0 v1 v2 v3:ℤ} (h:(((min ((v0+1)/2) (v1-v0))-(1:ℤ))≤(v2+(2*v3)))):0≤1+v2+2*v3+(-1)*((min ((v0+1)/2) (v1-v0))):=by omega
theorem _L150 {v0 v1:ℤ} (h:(v0-v1)%32=0):0≤(-1)*v0+v1+32*((v0-v1)/32):=by omega
theorem _L151 {v0 v1 v2 v3 v4:ℤ} (h:(((((((((15*v0)-(20*v1))+(3*v2))+(6*v3))+(2*v4))-(v2%2))+(50*(0:ℤ)))-(2*(0:ℤ)))≥0)):0≤15*v0+(-20)*v1+2*v2+6*v3+2*v4+2*(((v2)/2)):=by omega
theorem _L152 {v0 v1 v2 v3:ℤ} (h:2*v0=v1+4*(1:ℤ)-2*v2-4*v3):0≤2*v0+(-1)*v1+-4+2*v2+4*v3:=by omega
theorem _L153 {v0 v1 v2:ℤ} (h:(1:ℤ)=1→v0=0∨0<v1→v1+1≤v2+2*(1:ℤ)):(0≤v0+-1∨0≤(-1)*v0+-1∨0≤(-1)*v1+v2+1):=by omega
theorem _L154 {v0 v1 v2:ℤ} (h:(((v0-v1)-((v0-v1)%16))≤v2)):0≤(-16)*(((v0-v1)/16))+v2:=by omega
theorem _L155 {v0 v1 v2:ℤ} (h:(v0≤((max 0 ((2*v1)-v2))+(2*(1:ℤ))))):0≤2+(-1)*v0+((max (0) (2*v1-v2))):=by omega
theorem _L156 {v0 v1 v2 v3:ℤ} (h:(((1:ℤ)=1) → (((v0≤0) ∨ (v1=1)) ∧ ((v0>0) ∨ (v1=0)) ∧ ((v2≤0) ∨ (v3=1)) ∧ ((v2>0) ∨ (v3=0))))):(0≤ -1+v2∨0≤(-1)*v3):=by omega
theorem _L157 {v0 v1:ℤ} (h:(v0-v1)%64=0):0≤v0+(-1)*v1+(-64)*((v0-v1)/64):=by omega
theorem _L158 {v0 v1 v2:ℤ} (h:((-((v0+v1)%2))≤v2)):0≤v0+v1+(-2)*(((v0+v1)/2))+v2:=by omega
theorem _L159 {v0 v1 v2 v3:ℤ} (h:((v0>0)→(((v1+(0:ℤ))-(0:ℤ))≤(v2+(2*v3))))):(0≤(-1)*v0∨0≤(-1)*v1+v2+2*v3):=by omega
theorem _L160 {v0 v1 v2 v3:ℤ} (h:2*v0=v1+4*(0:ℤ)-2*v2-4*v3):0≤2*v0+(-1)*v1+2*v2+4*v3:=by omega
theorem _L161 {v0 v1:ℤ} (h:(v0=(if ((-v1)≤0) then 0 else (-v1)))):0≤v0+(-1)*((if ((-v1)≤0) then 0 else (-v1))):=by omega
theorem _L162 {v0 v1:ℤ} (h:(v0-v1)%64=0):0≤(-1)*v0+v1+64*((v0-v1)/64):=by omega
theorem _L163 {v0 v1:ℤ} (h:((v0%2)=v1)):0≤(-1)*v0+2*(((v0)/2))+v1:=by omega
theorem _L164 {v0 v1 v2 v3 v4:ℤ} (h:v0+4*(0:ℤ)≥v1-v2∨v0+4*(0:ℤ)≥2*v3+4*v4):(0≤v0+(-1)*v1+v2∨0≤v0+(-2)*v3+(-4)*v4):=by omega
theorem _L165 {v0 v1:ℤ} (h:(((v0-v1)%16)=0)):0≤(-1)*v0+v1+16*(((v0-v1)/16)):=by omega
theorem _L166 {v0 v1 v2:ℤ} (h:v0≤2*v1-v2):0≤2*v1+(-1)*v0+(-1)*v2:=by omega
theorem _L167 {v0 v1 v2 v3 v4:ℤ} (h:(((((((((9*v0)-(12*v1))+(2*v2))-(12*v3))+(8*v4))-(12*(v2%2)))+(40*(0:ℤ)))+(144*(0:ℤ)))≥0)):0≤9*v0+(-12)*v1+(-10)*v2+(-12)*v3+8*v4+24*(((v2)/2)):=by omega
theorem _L168 {v0 v1:ℤ} (h:((v0%2)=v1)):0≤v0+(-2)*(((v0)/2))+(-1)*v1:=by omega
theorem _L169 {v0 v1:ℤ} (h:(((v0+v1)%2)=0)):0≤(-1)*v1+(-1)*v0+2*(((v0+v1)/2)):=by omega
theorem _L170 {v0 v1 v2:ℤ} (h:v0=2*v1+v2):0≤v0+(-2)*v1+(-1)*v2:=by omega
theorem _L171 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:((v0>0) → ((v0≤(max ((-v1)-v2) ((-v3)-v4))) ∧ ((4*v0)≤(max (v5-(4*v1)) ((-v6)-(4*v4))))))):(0≤(-1)*v0∨0≤(-1)*v0+((max ((-v1)-v2) ((-v3)-v4)))):=by omega
theorem _L172 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:0<v0→v0≤max (-(v1+v2)) (-(v3+v4))∧4*v0≤max (v5-4*v1) (-v6-4*v4)):(0≤(-1)*v0∨0≤(-4)*v0+v5+(-4)*v1∨0≤(-4)*v0+(-1)*v6+(-4)*v4):=by omega
theorem _L173 {v0 v1 v2 v3:ℤ} (h:v0+v1=2*v2+v3):0≤(-1)*v0+(-1)*v1+2*v2+v3:=by omega
theorem _L174 {v0 v1 v2:ℤ} (h:((4*((v0-v1)/4))≤v2)):0≤(-4)*(((v0-v1)/4))+v2:=by omega
theorem _L175 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:((((((((((((17*v0)-(3*v1))-(16*v2))+(5*v3))+(10*v4))-(5*v5))-(6*(v3%2)))+(59*(0:ℤ)))-(16*(0:ℤ)))+(2*v6))+(7*(0:ℤ)))≥0)):0≤17*v0+(-3)*v1+(-16)*v2+(-1)*v3+10*v4+(-5)*v5+12*(((v3)/2))+2*v6:=by omega
theorem _L176 {v0 v1 v2:ℤ} (h:((((v0-v1)+v2)+2)≥0)):0≤2+(-1)*v1+v0+v2:=by omega
theorem _L177 {v0 v1 v2:ℤ} (h:(v0≤((if (((2*v1)-v2)≤0) then 0 else ((2*v1)-v2))+(2*(1:ℤ))))):0≤2+(-1)*v0+((if (((2*v1)-v2)≤0) then 0 else ((2*v1)-v2))):=by omega
theorem _L178 {v0 v1 v2 v3:ℤ} (h:(((1:ℤ)=1) → (((v0≤0) ∨ (v1=1)) ∧ ((v0>0) ∨ (v1=0)) ∧ ((v2≤0) ∨ (v3=1)) ∧ ((v2>0) ∨ (v3=0))))):(0≤ -1+v0∨0≤(-1)*v1):=by omega
theorem _L179 {v0 v1 v2 v3 v4 v5:ℤ} (h:((((-(v0%2))-v1)≤v2) ∨ (((v3-v1)-((v4-v5)%2))≤v2))):(0≤v0+v1+v2+(-2)*((v0/2))∨0≤v4+(-1)*v5+v1+(-1)*v3+v2+(-2)*(((v4-v5)/2))):=by omega
theorem _L180 {v0 v1 v2 v3:ℤ} (h:2*v0=v1+4*(1:ℤ)-2*v2-4*v3):0≤(-2)*v0+v1+4+(-2)*v2+(-4)*v3:=by omega
theorem _L181 {v0 v1 v2 v3:ℤ} (h:(((min ((v0+1)/2) (v1-v0))-(0:ℤ))≤(v2+(2*v3)))):0≤(-1)*((min ((((1+v0)/2))) (v1-v0)))+v2+2*v3:=by omega
theorem _L182 {v0 v1 v2 v3:ℤ} (h:(((min ((v0+1)/2) (v1-v0))-(0:ℤ))≤(v2+(2*v3)))):0≤v2+2*v3+(-1)*((min ((v0+1)/2) (v1-v0))):=by omega
theorem _L183 {v0 v1 v2 v3:ℤ} (h:((v0>0) → (((v1+(1:ℤ))-(1:ℤ))≤(v2+(2*v3))))):(0≤(-1)*v0∨0≤v2+(-1)*v1+2*v3):=by omega
theorem _L184 {v0 v1:ℤ} (h:-(v0+1)≤4*v1):0≤4*v1+v0+1:=by omega
theorem _L185 {v0 v1:ℤ} (h:(((v0+v1)+(3*(1:ℤ)))≥0)):0≤3+v0+v1:=by omega
theorem _L186 {v0 v1:ℤ} (h:(((v0+v1)+(3*(1:ℤ)))≥0)):0≤3+v1+v0:=by omega
theorem _L187 {v0 v1:ℤ} (h:((v0+v1)≥0)):0≤v1+v0:=by omega
theorem _L188 {v0 v1 v2 v3:ℤ} (h:(((1:ℤ)=1) → (((v0≤0) ∨ (v1=1)) ∧ ((v0>0) ∨ (v1=0)) ∧ ((v2≤0) ∨ (v3=1)) ∧ ((v2>0) ∨ (v3=0))))):(0≤(-1)*v2∨0≤ -1+v3):=by omega
theorem _L189 {v0 v1:ℤ} (h:v0=max 0 (-v1)):0≤v0+v1:=by omega
theorem _L190 {v0 v1 v2 v3:ℤ} (h:(((min ((v0+1)/2) (v1-v0))-(1:ℤ))≤(v2+(2*v3)))):0≤1+(-1)*((min ((((1+v0)/2))) (v1-v0)))+v2+2*v3:=by omega
theorem _L191 {v0 v1 v2 v3 v4 v5:ℤ} (h:((((v0-(0:ℤ))-v1)-(((max 0 (((v2-((v3+1)/2))-v4)-(0:ℤ)))+1)/2))≤v5)):0≤(-1)*v0+v1+(((1+((max (0) (v2-(((1+v3)/2))-v4-0))))/2))+v5:=by omega
theorem _L192 {v0 v1 v2:ℤ} (h:v0≤max 0 (2*v1-v2)+2*(1:ℤ)):(0≤(-1)*v0+2∨0≤(-1)*v0+2*v1+(-1)*v2+2):=by omega
theorem _L193 {v0 v1 v2:ℤ} (h:v0≤max 0 (2*v1-v2)+2*(1:ℤ)):(0≤(-1)*v0+2∨0≤(-1)*v0+2+2*v1+(-1)*v2):=by omega
theorem _L194 {v0 v1:ℤ} (h:((v0≥v1) ∨ (v0≥0))):(0≤(-1)*v1+v0∨0≤v0):=by omega
theorem _L195 {v0 v1:ℤ} (h:((v0-(v0%4))≤v1)):0≤(-4)*(((v0)/4))+v1:=by omega
theorem _L196 {v0 v1 v2 v3:ℤ} (h:((v0>0)→(((v1+(0:ℤ))-(1:ℤ))≤(v2+(2*v3))))):(0≤(-1)*v0∨0≤1+(-1)*v1+v2+2*v3):=by omega
theorem _L197 {v0 v1 v2 v3:ℤ} (h:min ((v0+1)/2) (v1-v0)-(1:ℤ)≤v2+2*v3):(0≤(-1)*((v0+1)/2)+1+v2+2*v3∨0≤(-1)*v1+v0+1+v2+2*v3):=by omega
theorem _L198 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:(((((v0+v1)-v2)-v3)-(((if (((((v4-((v5+1)/2))-v2)-(1:ℤ))+(0:ℤ))≤0) then 0 else ((((v4-((v5+1)/2))-v2)-(1:ℤ))+(0:ℤ)))+1)/2))≤v6)):0≤v2+(-1)*v0+(-1)*v1+v6+v3+((((if (((((v4-((v5+1)/2))-v2)-1)+0)≤0) then 0 else ((((v4-((v5+1)/2))-v2)-1)+0))+1)/2)):=by omega
theorem _L199 {v0 v1 v2 v3 v4 v5:ℤ} (h:((((((((((9*v0)-v1)-(10*v2))+(2*v3))+(4*v4))-v5)-(3*(v3%2)))+(31*(0:ℤ)))+(3*(0:ℤ)))≥0)):0≤9*v0+(-1)*v1+(-10)*v2+(-1)*v3+4*v4+(-1)*v5+6*(((v3)/2)):=by omega
theorem _L200 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:0≤35*v0-67*v1+17*v2+34*v3-v4-17*(v2%2)+138*(0:ℤ)-21*(0:ℤ)+32*v5+v6+(0:ℤ)):0≤35*v0+(-67)*v1+34*v3+(-1)*v4+34*(((v2)/2))+32*v5+v6:=by omega
theorem _L201 {v0 v1 v2:ℤ} (h:((v0≥v1) ∨ (v0≥v2))):(0≤(-1)*v1+v0∨0≤(-1)*v2+v0):=by omega
theorem _L202 {v0 v1 v2 v3 v4 v5 v6 v7:ℤ} (h:(((((((((((7*v0)-(3*v1))-(6*v2))-v3)+(2*v4))+(24*(0:ℤ)))+(3*v5))-(2*v6))+(2*(0:ℤ)))+(2*v7))≥0)):0≤7*v0+(-3)*v1+(-6)*v2+(-1)*v3+2*v4+3*v5+(-2)*v6+2*v7:=by omega
theorem _L203 {v0 v1 v2:ℤ} (h:((((1:ℤ)=1) ∧ ((v0=0) ∨ (v1>0))) → ((v1+1)≤(v2+(2*(1:ℤ)))))):(0≤(-1)*v1∨0≤1+(-1)*v1+v2):=by omega
theorem _L204 {v0 v1 v2 v3 v4 v5:ℤ} (h:(((((((((((4*v0)-(2*v1))-(1*v2))+(2*v3))-(3*v4))-(5*(v3%2)))+(17*(0:ℤ)))-(8*(0:ℤ)))+(1*v5))+(1*(0:ℤ)))≥0)):0≤4*v0+(-2)*v1+(-1)*v2+(-3)*v3+(-3)*v4+10*(((v3)/2))+v5:=by omega
theorem _L205 {v0 v1 v2 v3:ℤ} (h:((v0>0) → (((v1+(0:ℤ))-(0:ℤ))≤(v2+(2*v3))))):(0≤(-1)*v0∨0≤v2+(-1)*v1+2*v3):=by omega
theorem _L206 {v0 v1 v2:ℤ} (h:(1:ℤ)=1→v0=1→v1= -2→0≤v2):(0≤(-1)*v0∨0≤v0+-2∨0≤v1+1∨0≤(-1)*v1+-3∨0≤v2):=by omega
theorem _L207 {v0 v1 v2:ℤ} (h:((v0>0)→(v1=((2*v0)-v2)))):(0≤(-1)*v0∨0≤v1+(-2)*v0+v2):=by omega
theorem _L208 {v0 v1 v2 v3 v4:ℤ} (h:((((v0-v1)-v2)-(v3%2))≤v4)):0≤(-1)*v0+v1+v3+v2+(-2)*((v3/2))+v4:=by omega
theorem _L209 {v0 v1 v2 v3:ℤ} (h:((2*v0)=(((v1+(4*(1:ℤ)))-(2*v2))-(4*v3)))):0≤ -4+2*v2+(-1)*v1+4*v3+2*v0:=by omega
theorem _L210 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:((((((((((((17*v0)-(3*v1))-(16*v2))+(5*v3))+(10*v4))-(5*v5))-(6*(v3%2)))+(59*(1:ℤ)))-(16*(1:ℤ)))+(2*v6))+(7*(0:ℤ)))≥0)):0≤43+17*v0+(-3)*v1+(-16)*v2+(-1)*v3+10*v4+(-5)*v5+12*(((v3)/2))+2*v6:=by omega
theorem _L211 {v0 v1 v2:ℤ} (h:v0+2*((v1-v0)/4)≤v2):0≤(-1)*v0+v2+(-2)*((v1-v0)/4):=by omega
theorem _L212 {v0 v1:ℤ} (h:2*((v0+1)/2)-2*(0:ℤ)≤v1):0≤v1+(-2)*((v0+1)/2):=by omega
theorem _L213 {v0 v1 v2:ℤ} (h:v0=v1+2*v2):0≤(-1)*v0+v1+2*v2:=by omega
theorem _L214 {v0 v1 v2 v3 v4 v5 v6 v7:ℤ} (h:(((((((((((7*v0)-(3*v1))-(6*v2))-v3)+(2*v4))+(24*(1:ℤ)))+(3*v5))-(2*v6))+(2*(0:ℤ)))+(2*v7))≥0)):0≤24+7*v0+(-3)*v1+(-6)*v2+(-1)*v3+2*v4+3*v5+(-2)*v6+2*v7:=by omega
theorem _L215 {v0 v1 v2 v3:ℤ} (h:((v0+(2*(min v1 v2)))≤v3)):0≤(-1)*v0+v3+(-2)*((min v1 v2)):=by omega
theorem _L216 {v0 v1 v2 v3 v4:ℤ} (h:((((v0-v1)-v2)-(4*((v3/4)%2)))≤v4)):0≤(-1)*v0+v1+v2+4*(((v3)/4))+(-8)*((((((v3)/4)))/2))+v4:=by omega
theorem _L217 {v0 v1 v2:ℤ} (h:((v0+(2*((v1-v0)/4)))≤v2)):0≤(-1)*v0+(-2)*(((v1-v0)/4))+v2:=by omega
theorem _L218 {v0 v1:ℤ} (h:((v0%2)=v1)):0≤v0+(-1)*v1+(-2)*((v0/2)):=by omega
theorem _L219 {v0 v1 v2:ℤ} (h:(((0:ℤ)≥(v0-(4*v1))) ∨ ((0:ℤ)≥(4*(v2-v1))))):(0≤(-1)*v0+4*v1∨0≤(-1)*v2+v1):=by omega
theorem _L220 {v0 v1 v2 v3:ℤ} (h:(v0=(max (v1+(3*(0:ℤ))) (max (((4*v2)+(4*(0:ℤ)))-(0:ℤ)) ((((2*v2)+v1)+(2*(0:ℤ)))-v3))))):0≤(-1)*v0+((max (v1+3*0) (((max (4*v2+4*0-0) (2*v2+v1+2*0-v3)))))):=by omega
theorem _L221 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:((((((((((((8*v0)-(1*v1))-(8*v2))+(3*v3))+(9*v4))-(4*v5))-(5*(v3%2)))+(31*(0:ℤ)))-(17*(0:ℤ)))+(2*v6))+(24*(0:ℤ)))≥0)):0≤8*v0+(-1)*v1+(-8)*v2+(-2)*v3+9*v4+(-4)*v5+10*(((v3)/2))+2*v6:=by omega
theorem _L222 {v0:ℤ} (h:((v0%4)=0)):0≤(-1)*v0+4*((v0/4)):=by omega
theorem _L223 {v0 v1:ℤ} (h:((v0%2)=v1)):0≤(-1)*v0+v1+2*((v0/2)):=by omega
theorem _L224 {v0 v1 v2 v3 v4 v5:ℤ} (h:(((((((((((4*v0)-(2*v1))-(1*v2))+(2*v3))-(3*v4))-(5*(v3%2)))+(17*(0:ℤ)))-(8*(0:ℤ)))+(1*v5))+(1*(1:ℤ)))≥0)):0≤1+4*v0+(-2)*v1+(-1)*v2+(-3)*v3+(-3)*v4+10*(((v3)/2))+v5:=by omega
theorem _L225 {v0 v1 v2 v3 v4 v5:ℤ} (h:(((((((((((4*v0)-(2*v1))-(1*v2))+(2*v3))-(3*v4))-(5*(v3%2)))+(17*(1:ℤ)))-(8*(1:ℤ)))+(1*v5))+(1*(0:ℤ)))≥0)):0≤9+4*v0+(-2)*v1+(-1)*v2+(-3)*v3+(-3)*v4+10*(((v3)/2))+v5:=by omega
theorem _L226 {v0 v1 v2:ℤ} (h:(((v0-v1)-((v0-v1)%32))≤v2)):0≤(-32)*(((v0-v1)/32))+v2:=by omega
theorem _L227 {v0:ℤ} (h:((v0%4)=0)):0≤(-1)*v0+4*((v0)/4):=by omega
theorem _L228 {v0 v1:ℤ} (h:((v0+v1)≥0)):0≤v0+v1:=by omega
theorem _L229 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:(((((v0+v1)-v2)-v3)-(((max 0 ((((v4-((v5+1)/2))-v2)-(1:ℤ))+(1:ℤ)))+1)/2))≤v6)):0≤(-1)*v0+(-1)*v1+v2+v3+(((1+((max (0) (v4-(((1+v5)/2))-v2-1+1))))/2))+v6:=by omega
theorem _L230 {v0 v1 v2 v3:ℤ} (h:((v0+(2*(min v1 v2)))≤v3)):0≤(-1)*v0+(-2)*((min (v1) (v2)))+v3:=by omega
theorem _L231 {v0 v1 v2 v3 v4 v5:ℤ} (h:v0≤ -v1-2*min (v2+v3) (v4+v5)):(0≤(-1)*v0+(-1)*v1+(-2)*v2+(-2)*v3∨0≤(-1)*v0+(-1)*v1+(-2)*v4+(-2)*v5):=by omega
theorem _L232 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:0≤6*v0-4*v1-2*v2+v3+11*v4-4*v5-v3%2+28*(1:ℤ)-6*(0:ℤ)+3*v6):0≤6*v0+(-4)*v1+(-2)*v2+2*(((v3)/2))+11*v4+(-4)*v5+28+3*v6:=by omega
theorem _L233 {v0 v1 v2 v3 v4 v5 v6:ℤ} (h:0≤6*v0-4*v1-2*v2+v3+11*v4-4*v5-v3%2+28*(1:ℤ)-6*(1:ℤ)+3*v6):0≤6*v0+(-4)*v1+(-2)*v2+2*(((v3)/2))+11*v4+(-4)*v5+22+3*v6:=by omega
theorem _L234 {v0 v1 v2:ℤ} (h:(((v0-v1)-((v0-v1)%2))≤v2)):0≤v2+(-2)*(((v0-v1)/2)):=by omega
theorem _L235 {v0:ℤ} (h:((v0%4)=0)):0≤v0+(-4)*((v0)/4):=by omega
theorem _L236 {v0 v1 v2 v3 v4 v5 v6 v7:ℤ} (h:0≤v0-5*v1+12*v2-v3+6*(1:ℤ)+4*v4+5*v5-v6+2*(0:ℤ)+2*v7):0≤v0+(-5)*v1+12*v2+(-1)*v3+6+4*v4+5*v5+(-1)*v6+2*v7:=by omega
theorem _L237 {v0:ℤ} (h:((v0%8)=0)):0≤(-1)*v0+8*(((v0)/8)):=by omega
theorem _L238 {v0 v1 v2 v3:ℤ} (h:0<v0→v1+(1:ℤ)-(1:ℤ)≤v2+2*v3):(0≤(-1)*v0∨0≤(-1)*v1+v2+2*v3):=by omega
theorem _L239 {v0 v1:ℤ} (h:(v0-v1)%8=0):0≤v0+(-1)*v1+(-8)*((v0-v1)/8):=by omega
theorem _L240 {v0 v1 v2 v3 v4 v5 v6 v7:ℤ} (h:0≤v0-5*v1+12*v2-v3+6*(0:ℤ)+4*v4+5*v5-v6+2*(0:ℤ)+2*v7):0≤v0+(-5)*v1+12*v2+(-1)*v3+4*v4+5*v5+(-1)*v6+2*v7:=by omega
end L
end ProximityPrize.SubmissionBinaryLower.ubP.Gap74RePair
namespace ProximityPrize.SubmissionBinaryLower.uhf
def uev (e i b H:ℤ):Prop:=(e=0∧i=0∧b=0∧H=0)∨(e=1∧i=0∧b=0∧H=0)∨(e=1∧i=0∧b=0∧H=1)∨(e=1∧i=1∧b=0∧H=0)∨(e=1∧i=1∧b=1∧H=0)
end ProximityPrize.SubmissionBinaryLower.uhf

namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev q := Formula.le (.num 0)
private abbrev o := Formula.alt
private abbrev k := Expr.num
private abbrev a := Expr.add
private abbrev m := Expr.mulL
private abbrev v := Expr.var
abbrev jVa:=(v 30)
abbrev jVGS:=(a (k 1) jVa)
abbrev jVB:=(v 10)
abbrev jVAA:=(m (-2) jVB)
abbrev jVy:=(m (-1) jVa)
abbrev jVAG:=(m 2 jVB)
abbrev jVt:=(v 31)
abbrev jVCl:=(l (q jVt))
abbrev jVCE:=(m (-2) jVa)
abbrev jVAb:=(v 41)
abbrev jV1:=(m (-1) jVt)
abbrev jVDA:=(q jV1)
abbrev jVBf:=(m 2 jVa)
abbrev jVBH:=(m (-1) jVAb)
abbrev jV3:=(v 32)
abbrev jV5:=(m (-1) jV3)
abbrev jVD:=(m (-1) jVB)
abbrev jV0:=(v 33)
abbrev jVCZ:=(l (q jV0))
abbrev jV4:=(m (-1) jV0)
abbrev jVDd:=(q jV4)
abbrev jVA:=(m (-1) (v 8))
abbrev jVAC:=(v 34)
abbrev jVLZ:=(m (-4) jVa)
abbrev jVX:=(v 27)
abbrev jVAR:=(m (-1) jVAC)
abbrev jVMq:=(m 4 jVa)
abbrev jVm:=(m (-1) jVX)
abbrev jVAO:=(v 35)
abbrev jVOF:=(q (a jVAO jVAR))
abbrev jVAW:=(m (-1) jVAO)
abbrev jVYU:=(a jVAW jVAC)
abbrev jVAK:=(v 36)
abbrev jVBM:=(v 44)
abbrev jVV:=(v 26)
abbrev jVAU:=(m (-1) jVAK)
abbrev jVBT:=(m (-1) jVBM)
abbrev jVH:=(m (-1) (v 2))
abbrev jVs:=(m (-1) jVV)
abbrev jVP:=(m (-1) (v 3))
abbrev jVAB:=(v 37)
abbrev jVAQ:=(v 39)
abbrev jVAm:=(m (-1) jVAQ)
abbrev jVBA:=(m 4 (v 3))
abbrev jVAS:=(m (-1) jVAB)
abbrev jVYV:=(m (-4) jVBM)
abbrev jVj:=(m (-1) (v 0))
abbrev jVBC:=(m (-4) (v 3))
abbrev jVG:=(v 11)
abbrev jVAD:=(m (-2) jVG)
abbrev jVJG:=(l (q (a (v 8) jVAD)))
abbrev jVEe:=(a (k 1) jVA)
abbrev jVAH:=(m 2 jVG)
abbrev jVYW:=(a jVEe jVAH)
abbrev jVF2:=(l (q jVYW))
abbrev jVv:=(v 25)
abbrev jVA3:=(v 43)
abbrev jVBQ:=(m (-1) jVA3)
abbrev jVI:=(v 12)
abbrev jVEq:=(m (-4) jVI)
abbrev jVEQ:=(a (v 2) jVP)
abbrev jVL:=(v 13)
abbrev jVCr:=(m (-4) jVL)
abbrev jVK:=(v 14)
abbrev jVFk:=(m (-4) jVK)
abbrev jVTD:=(l (q (a (v 5) jVFk)))
abbrev jVM:=(v 15)
abbrev jVDj:=(m (-4) jVM)
abbrev jVYX:=(l (q (a (v 6) jVDj)))
abbrev jVc:=(v 16)
abbrev jVCs:=(m (-4) jVc)
abbrev jVT:=(v 17)
abbrev jVCa:=(m (-4) jVT)
abbrev jVhB:=(q (a (v 7) jVCa))
abbrev jVYY:=(a jVK jVc)
abbrev jVZ:=(v 18)
abbrev jVAq:=(m (-2) jVZ)
abbrev jVq:=(m (-1) jVK)
abbrev jVD1:=(a (k 1) jVq)
abbrev jVr:=(m (-1) jVc)
abbrev jVA0:=(m 2 jVZ)
abbrev jVh:=(v 19)
abbrev jVAs:=(m (-2) jVh)
abbrev jVYZ:=(l (q (a jVL jVAs)))
abbrev jVk:=(m (-1) jVL)
abbrev jVDk:=(a (k 1) jVk)
abbrev jVAt:=(m 2 jVh)
abbrev jVTE:=(l (q (a jVDk jVAt)))
abbrev jVS:=(v 20)
abbrev jVA7:=(m (-2) jVS)
abbrev jVYa:=(a jVK jVA7)
abbrev jVBO:=(m 2 jVS)
abbrev jVYb:=(l (q (a jVD1 jVBO)))
abbrev jVW:=(v 21)
abbrev jVA6:=(m (-2) jVW)
abbrev jVN:=(m (-1) jVI)
abbrev jVGz:=(a (k 1) jVN)
abbrev jVBX:=(m 2 jVW)
abbrev jVO:=(v 22)
abbrev jVA4:=(m (-2) jVO)
abbrev jVBI:=(m 2 jVO)
abbrev jVU:=(v 23)
abbrev jVA2:=(m (-2) jVU)
abbrev jVpp:=(a (a (a jVK jVM) jVI) jVA2)
abbrev jVo:=(m (-1) jVM)
abbrev jVBD:=(m 2 jVU)
abbrev jVBJ:=(l (q (v 8)))
abbrev jVCR:=(l (q jVX))
abbrev jVAM:=(v 38)
abbrev jVF3:=(m (-2) jVAM)
abbrev jVAY:=(v 42)
abbrev jVAp:=(m (-1) jVAY)
abbrev jVF4:=(m 2 jVAM)
abbrev jVAd:=(m (-1) jVAM)
abbrev jVB8:=(m (-2) jVv)
abbrev jVCG:=(m 2 jVv)
abbrev jVC2:=(l (q jVa))
abbrev jVDH:=(m 2 jVAb)
abbrev jVu:=(v 28)
abbrev jVd:=(v 29)
abbrev jVw:=(m (-1) jVd)
abbrev jVHn:=(l (q jVAY))
abbrev jVTF:=(l (q (a (k 1) jVAp)))
abbrev jVG0:=(l (q jVBM))
abbrev jVAF:=(m (-2) (v 9))
abbrev jV6:=(m 2 (v 9))
abbrev jVC:=(m (-1) (v 9))
abbrev jVHJ:=(a (v 1) jVC)
abbrev jVBp:=(m (-2) jVV)
abbrev jVe:=(m (-1) (v 1))
abbrev jVGT:=(a jVe (v 9))
abbrev jVBl:=(m 2 jVV)
abbrev jV7:=(m 2 (v 2))
abbrev jVYc:=(a jVAm jVAO)
abbrev jVMr:=(a (k 1) jVAQ)
abbrev jVAZ:=(v 40)
abbrev jVA1:=(m (-1) jVAZ)
abbrev jVJv:=(q jVA1)
abbrev jVTG:=(a jVA1 jVAK)
abbrev jVMs:=(m (-4) jVAZ)
abbrev jVBv:=(l (q jVv))
abbrev jVJH:=(l (q jVAZ))
abbrev jVBB:=(m 4 (v 2))
abbrev jVA8:=(m 2 (v 5))
abbrev jVz:=(m (-1) jVu)
abbrev jVAE:=(m 2 (v 8))
abbrev jVAv:=(m (-2) (v 5))
abbrev jVAJ:=(m (-2) (v 8))
abbrev jVBi:=(m (-4) (v 2))
abbrev jVAx:=(m 2 (v 6))
abbrev jVAy:=(m (-2) (v 6))
abbrev jVY:=(m (-1) (v 4))
abbrev jV8:=(m (-2) (v 2))
abbrev jV9:=(m (-1) jVv)
abbrev jVF:=(m (-1) (v 7))
abbrev jVQ:=(m (-1) (v 6))
abbrev jVhC:=(q (a (v 5) jVQ))
abbrev jVEr:=(l (o jVhC (q (v 5))))
abbrev jVE:=(m (-1) (v 5))
abbrev jVhD:=(q (a (v 6) jVE))
abbrev jVDI:=(l (o jVhD (q (v 6))))
abbrev jVDl:=(l (o (q jVE) (q jVQ)))
abbrev jVDe:=(l (o (q (a (v 4) jVF)) (q (a (v 4) jVQ))))
abbrev jVQI:=(o (q (a (v 7) jVY)) (q (a (v 7) jVQ)))
abbrev jVhE:=(q (a (v 6) jVF))
abbrev jVCu:=(l (o (q (a (v 6) jVY)) jVhE))
abbrev jVCv:=(q jVs)
abbrev jVJI:=(q jVBT)
abbrev jVHK:=(m 2 jVAZ)
abbrev jVIX:=(m (-2) jVAZ)
abbrev jVDt:=(m 6 (v 9))
abbrev jVDT:=(m 4 jVG)
abbrev jVDu:=(m 4 jVI)
abbrev jVE5:=(a jVH (v 3))
abbrev jVDU:=(m 4 jVL)
abbrev jVEC:=(m 4 jVK)
abbrev jVYd:=(l (q (a jVE jVEC)))
abbrev jVDf:=(m 4 jVM)
abbrev jVYe:=(l (q (a jVQ jVDf)))
abbrev jVCM:=(m 4 jVc)
abbrev jVCm:=(m 4 jVT)
abbrev jVYf:=(l (q (a jVF jVCm)))
abbrev jVf:=(v 24)
abbrev jVg:=(m (-1) jVT)
abbrev jVYg:=(a jVg jVM)
abbrev jVOG:=(a jVr jVM)
abbrev jV2:=(k (-1))
abbrev jVHL:=(a jV2 jVz)
abbrev jVDm:=(m (-4) jVG)
abbrev jVp:=(m (-1) jVf)
abbrev jVYh:=(a jVq jVo)
abbrev jVG1:=(a jV2 jVK)
abbrev jVYi:=(a jVG1 jVM)
abbrev jVJ:=(m (-1) jVG)
abbrev jVDn:=(a jV2 jVJ)
abbrev jVCb:=(l (o (q jVDn) (q jVG)))
abbrev jVn:=(m (-1) jVZ)
abbrev jVHo:=(a jV2 jVn)
abbrev jVHp:=(l (o (q jVHo) (q jVZ)))
abbrev jVHq:=(a jV2 jVq)
abbrev jVCw:=(l (o (q jVHq) (q jVK)))
abbrev jVJw:=(a jV2 (v 0))
abbrev jVEs:=(l (o (q jVj) (q jVJw)))
abbrev jVJx:=(q jVk)
abbrev jVEt:=(a jV2 jVL)
abbrev jVMt:=(q jVEt)
abbrev jVCn:=(l (o jVJx jVMt))
abbrev jVCy:=(a jV2 (v 8))
abbrev jVMu:=(l (o (q (a jVA jVAH)) (q (a jVCy jVAD))))
abbrev jVi:=(m (-1) jVh)
abbrev jVF5:=(a jV2 jVi)
abbrev jVIY:=(l (o (q jVF5) (q jVh)))
abbrev jVl:=(m (-1) jVS)
abbrev jVGU:=(a jV2 jVl)
abbrev jVHr:=(l (o (q jVGU) (q jVS)))
abbrev jVDV:=(a jV2 jVB)
abbrev jVE6:=(l (o (q jVD) (q jVDV)))
abbrev jVHs:=(a (k 1) jVJ)
abbrev jVAc:=(k (-2))
abbrev jVLa:=(a jVAc jVG)
abbrev jVKj:=(l (o (q jVHs) (q jVLa)))
abbrev jVDW:=(q jVi)
abbrev jVEu:=(a jV2 jVh)
abbrev jVIZ:=(l (o jVDW (q jVEu)))
abbrev jVx:=(m (-1) jVW)
abbrev jVHM:=(a jV2 jVx)
abbrev jVKk:=(l (o (q jVHM) (q jVW)))
abbrev jVCh:=(q jVn)
abbrev jVOH:=(a jV2 jVZ)
abbrev jVLb:=(q jVOH)
abbrev jVJJ:=(l (o jVCh jVLb))
abbrev jVLc:=(a jVAc jVI)
abbrev jVIa:=(l (o (q jVGz) (q jVLc)))
abbrev jVED:=(q jVo)
abbrev jVIb:=(a jV2 jVM)
abbrev jVKl:=(q jVIb)
abbrev jVEf:=(l (o jVED jVKl))
abbrev jVDB:=(q jVx)
abbrev jVF6:=(a jV2 jVW)
abbrev jVLd:=(q jVF6)
abbrev jVIc:=(l (o jVDB jVLd))
abbrev jVb:=(m (-1) jVO)
abbrev jVDJ:=(q jVb)
abbrev jVGV:=(a jV2 jVO)
abbrev jVKm:=(q jVGV)
abbrev jVLe:=(l (o jVDJ jVKm))
abbrev jVMv:=(a (k 2) jVb)
abbrev jVAa:=(k (-3))
abbrev jVKn:=(a jVAa jVO)
abbrev jVhF:=(o (q jVMv) (q jVKn))
abbrev jVR:=(m (-1) jVU)
abbrev jVGW:=(a (k 1) jVR)
abbrev jVLf:=(a jVAc jVU)
abbrev jVYj:=(o (q jVGW) (q jVLf))
abbrev jVEE:=(a jV2 jVI)
abbrev jVJK:=(a (k 1) jVx)
abbrev jVYk:=(a jVAc jVW)
abbrev jVYl:=(o (q jVJK) (q jVYk))
abbrev jVJy:=(a (k 3) jVR)
abbrev jVBE:=(k (-4))
abbrev jVYm:=(a jVBE jVU)
abbrev jVYn:=(o (q jVJy) (q jVYm))
abbrev jVBU:=(k (-5))
abbrev jVTH:=(o (q (a (k 4) jVo)) (q (a jVBU jVM)))
abbrev jVHt:=(a (k 1) jVd)
abbrev jVYo:=(a (k 2) jVx)
abbrev jVYp:=(a jVAa jVW)
abbrev jVhG:=(o (q jVYo) (q jVYp))
abbrev jVCN:=(k (-7))
abbrev jVQJ:=(o (q (a (k 6) jVg)) (q (a jVCN jVT)))
abbrev jVBm:=(k (-6))
abbrev jVpq:=(o (q (a (k 5) jVb)) (q (a jVBm jVO)))
abbrev jVFl:=(a jV2 jVp)
abbrev jVQK:=(o (q jVFl) (q jVf))
abbrev jVC3:=(k 14)
abbrev jVD2:=(k (-15))
abbrev jVhH:=(l (o (q (a jVC3 jVr)) (q (a jVD2 jVc))))
abbrev jVOI:=(a jVAc jVk)
abbrev jVJL:=(a (k 1) jVL)
abbrev jVYq:=(a jVAc jVi)
abbrev jVId:=(a (k 1) jVh)
abbrev jVhI:=(l (o (q (a (k 6) jVb)) (q (a jVCN jVO))))
abbrev jVBc:=(k (-8))
abbrev jVpr:=(o (q (a (k 7) jVb)) (q (a jVBc jVO)))
abbrev jVCS:=(k (-9))
abbrev jVps:=(o (q (a (k 8) jVo)) (q (a jVCS jVM)))
abbrev jVYr:=(o (q (a (k 8) jVR)) (q (a jVCS jVU)))
abbrev jVDK:=(k (-10))
abbrev jVQL:=(o (q (a (k 9) jVN)) (q (a jVDK jVI)))
abbrev jVHN:=(a jV2 (v 2))
abbrev jVAg:=(m 2 jVK)
abbrev jVAi:=(m (-2) jVK)
abbrev jVER:=(a jV2 (v 9))
abbrev jVGX:=(l (o (q jVC) (q jVER)))
abbrev jVhJ:=(l (o (q (a (k 4) jVx)) (q (a jVBU jVW))))
abbrev jVhK:=(o (q (a (k 9) jVg)) (q (a jVDK jVT)))
abbrev jVHO:=(a jV2 jVG)
abbrev jVES:=(l (o (q jVJ) (q jVHO)))
abbrev jVJM:=(k (-22))
abbrev jVhL:=(l (o (q (a (k 21) jVr)) (q (a jVJM jVc))))
abbrev jVKo:=(q jVAd)
abbrev jVpt:=(o (q (a (k 9) jVn)) (q (a jVDK jVZ)))
abbrev jVD3:=(k 10)
abbrev jVD4:=(k (-11))
abbrev jVYs:=(o (q (a jVD3 jVN)) (q (a jVD4 jVI)))
abbrev jVhM:=(l (o (q (a (k 5) jVx)) (q (a jVBm jVW))))
abbrev jVEN:=(k 11)
abbrev jVET:=(k (-12))
abbrev jVhN:=(l (o (q (a jVEN jVb)) (q (a jVET jVO))))
abbrev jVEU:=(k 12)
abbrev jVE7:=(k (-13))
abbrev jVpu:=(o (q (a jVEU jVR)) (q (a jVE7 jVU)))
abbrev jVFm:=(k (-14))
abbrev jVpv:=(o (q (a (k 13) jVn)) (q (a jVFm jVZ)))
abbrev jVDv:=(k 15)
abbrev jVFR:=(k (-16))
abbrev jVYt:=(o (q (a jVDv jVN)) (q (a jVFR jVI)))
abbrev jVFn:=(k (-17))
abbrev jVJN:=(a jV2 jVy)
abbrev jVF7:=(k (-18))
abbrev jVpw:=(o (q (a (k 17) jVg)) (q (a jVF7 jVT)))
abbrev jVhO:=(l (o (q (a (k 17) jVn)) (q (a jVF7 jVZ))))
abbrev jVEF:=(k 18)
abbrev jVE8:=(k (-19))
abbrev jVpx:=(o (q (a jVEF jVg)) (q (a jVE8 jVT)))
abbrev jVpy:=(o (q (a (k 17) jVR)) (q (a jVF7 jVU)))
abbrev jVpz:=(o (q (a jVEF jVb)) (q (a jVE8 jVO)))
abbrev jVJO:=(a jVAc jVL)
abbrev jVJz:=(k (-20))
abbrev jVhP:=(l (o (q (a (k 19) jVo)) (q (a jVJz jVM))))
abbrev jVG2:=(k (-21))
abbrev jVp0:=(o (q (a (k 20) jVn)) (q (a jVG2 jVZ)))
abbrev jVp1:=(o (q (a (k 20) jVg)) (q (a jVG2 jVT)))
abbrev jVp2:=(o (q (a (k 20) jVb)) (q (a jVG2 jVO)))
abbrev jVhQ:=(l (o (q (a (k 21) jVo)) (q (a jVJM jVM))))
abbrev jVEV:=(k 22)
abbrev jVFS:=(k (-23))
abbrev jVp3:=(o (q (a jVEV jVo)) (q (a jVFS jVM)))
abbrev jVGY:=(k (-24))
abbrev jVhR:=(l (o (q (a jVEV jVb)) (q (a jVFS jVO))))
abbrev jVp4:=(o (q (a (k 23) jVo)) (q (a jVGY jVM)))
abbrev jVEW:=(k 24)
abbrev jVF8:=(k (-25))
abbrev jVp5:=(o (q (a jVEW jVo)) (q (a jVF8 jVM)))
abbrev jVHu:=(k (-26))
abbrev jVp6:=(o (q (a (k 25) jVo)) (q (a jVHu jVM)))
abbrev jVHP:=(k (-27))
abbrev jVMw:=(k (-28))
abbrev jVp7:=(o (q (a (k 27) jVN)) (q (a jVMw jVI)))
abbrev jVIe:=(k (-30))
abbrev jVLg:=(k (-29))
abbrev jVp8:=(o (q (a (k 28) jVo)) (q (a jVLg jVM)))
abbrev jVYu:=(a (k 2) jVh)
abbrev jVYv:=(o (q (a jVAa jVi)) (q jVYu))
abbrev jVE9:=(a jV2 jVH)
abbrev jVHQ:=(a (k 1) jVu)
abbrev jVBn:=(m (-2) jVu)
abbrev jVBd:=(m 2 jVu)
abbrev jVKp:=(a (k 1) jV3)
abbrev jVF9:=(m (-4) jVu)
abbrev jVJ0:=(a jV2 jV5)
abbrev jVHv:=(m 4 jVu)
abbrev jVOJ:=(q (a jV0 jV5))
abbrev jVYw:=(a jV4 jV3)
abbrev jVGA:=(a jV2 jVU)
abbrev jVKq:=(q jVGA)
abbrev jVDX:=(q jVw)
abbrev jVhS:=(l (o jVKq jVDX))
abbrev jVCW:=(q jVp)
abbrev jVIf:=(a jV2 jVa)
abbrev jVOK:=(q jVIf)
abbrev jVD5:=(a (k 1) jVF)
abbrev jVYx:=(a (v 1) jVH)
abbrev jVMx:=(a (k 3) jVY)
abbrev jVMy:=(l (q (a (v 6) jVCs)))
abbrev jVYy:=(a jVL jVM)
abbrev jVAo:=(m (-2) jVT)
abbrev jVYz:=(a jVDk jVo)
abbrev jVAz:=(m 2 jVT)
abbrev jVLh:=(l (q (v 7)))
abbrev jVDY:=(m (-2) jVAC)
abbrev jVDZ:=(m 2 jVAC)
abbrev jVQM:=(a jVAS jVAC)
abbrev jVC4:=(l (q jVu))
abbrev jVCc:=(m 2 jVAB)
abbrev jVY0:=(a jVm jVt)
abbrev jVGZ:=(l (q jVAM))
abbrev jVY1:=(a (k 1) jVAd)
abbrev jVBs:=(m (-2) (v 1))
abbrev jVJP:=(a (k 1) jVAO)
abbrev jVBy:=(l (q jVU))
abbrev jVhT:=(q (a jVAM jVw))
abbrev jVhU:=(q (a jVAd jVd))
abbrev jVY2:=(l (q (a (v 0) jVy)))
abbrev jVFA:=(l (q jVAK))
abbrev jVBY:=(m 4 (v 1))
abbrev jVAu:=(m 2 (v 4))
abbrev jVAk:=(m 2 (v 7))
abbrev jVAl:=(m (-2) (v 4))
abbrev jVAh:=(m (-2) (v 7))
abbrev jVCO:=(m (-4) (v 1))
abbrev jVBR:=(m 2 (v 1))
abbrev jVDL:=(a (v 4) jVE)
abbrev jVOL:=(q (v 4))
abbrev jVJQ:=(l (o (q jVDL) jVOL))
abbrev jVhV:=(l (o (q (a (v 6) jVP)) jVhD))
abbrev jVQN:=(o (q (a (v 5) jVP)) jVhC)
abbrev jVLi:=(l (q (a jVU jVp)))
abbrev jVOM:=(l (q (a jVR jVf)))
abbrev jVDw:=(m 2 jVAK)
abbrev jVhW:=(q (a jVAQ jVA1))
abbrev jVhX:=(q (a jVAm jVAZ))
abbrev jVON:=(m 15 jVV)
abbrev jVY3:=(m (-20) jVAK)
abbrev jVGB:=(m (-2) jVAK)
abbrev jVDo:=(m 4 jVB)
abbrev jVLj:=(l (q (a jVQ jVCM)))
abbrev jVQO:=(a jVr jVK)
abbrev jVY4:=(a jVo jVK)
abbrev jVEg:=(a jV2 jVs)
abbrev jVY5:=(a jVEg jVX)
abbrev jVD6:=(m (-4) jVB)
abbrev jVEX:=(a jV2 jVD)
abbrev jVFT:=(l (o (q jVEX) (q jVB)))
abbrev jVLk:=(q jVEE)
abbrev jVCd:=(l (o (q jVN) jVLk))
abbrev jVY6:=(a jVu jVAF)
abbrev jVFB:=(a jV2 (v 7))
abbrev jVFU:=(a jV2 jVN)
abbrev jVDM:=(l (o (q jVFU) (q jVI)))
abbrev jVhY:=(l (o (q (a jVk jVAt)) (q (a jVEt jVAs))))
abbrev jVFV:=(q jVq)
abbrev jVLl:=(q jVG1)
abbrev jVEh:=(l (o jVFV jVLl))
abbrev jVGa:=(a (k 1) jVD)
abbrev jVJ1:=(a jVAc jVB)
abbrev jVLm:=(l (o (q jVGa) (q jVJ1)))
abbrev jVQP:=(a jVAc jVK)
abbrev jVGb:=(l (o (q jVD1) (q jVQP)))
abbrev jVGC:=(a jV2 jVm)
abbrev jVOO:=(l (o (q jVGC) (q jVX)))
abbrev jVCX:=(q jV9)
abbrev jVKr:=(a jV2 jVv)
abbrev jVHw:=(q jVKr)
abbrev jVOP:=(l (o jVCX jVHw))
abbrev jVhZ:=(o (q (a jVAa jVg)) (q (a (k 2) jVT)))
abbrev jVY7:=(a jV5 jVAG)
abbrev jVHx:=(q jVAU)
abbrev jVDg:=(m 2 jV3)
abbrev jVA5:=(v 45)
abbrev jVBK:=(m (-1) jVA5)
abbrev jVFW:=(q jVAS)
abbrev jVp9:=(a (a (a jVAS jVA5) jVD) jVA)
abbrev jVJR:=(a (k 1) jVAB)
abbrev jVOQ:=(a (k 1) jVAM)
abbrev jVHy:=(m (-4) jV3)
abbrev jVFC:=(m (-2) jV3)
abbrev jVLn:=(m 4 jV3)
abbrev jVqA:=(o (q (a jVAm (v 8))) (q (a jVAm jVAM)))
abbrev jVAw:=(v 48)
abbrev jVBL:=(m (-1) jVAw)
abbrev jVqB:=(q (a (a jVAb (v 0)) jVBA))
abbrev jVLo:=(m (-4) jVAw)
abbrev jVqC:=(q (a (a jVBH jVj) jVBC))
abbrev jVDN:=(q jVm)
abbrev jVLp:=(a jV2 jV0)
abbrev jVha:=(o jVDN (q jVLp))
abbrev jVKs:=(a jV2 jVX)
abbrev jVLq:=(q jVKs)
abbrev jVC5:=(q jVz)
abbrev jVY8:=(a jV2 jVAC)
abbrev jVY9:=(o jVC5 (q jVY8))
abbrev jVD7:=(l (q jVAO))
abbrev jVFD:=(q jVAW)
abbrev jVKt:=(a jV2 jVAW)
abbrev jVhb:=(q (a jVJP jVAD))
abbrev jVZA:=(a jVAW jVAH)
abbrev jVAP:=(m (-2) jVI)
abbrev jVLr:=(l (q (a (v 8) jVAP)))
abbrev jVAL:=(m 2 jVI)
abbrev jVKu:=(l (q (a jVEe jVAL)))
abbrev jVBZ:=(v 47)
abbrev jVBg:=(m (-1) jVBZ)
abbrev jVOR:=(l (q (a (v 5) jVDj)))
abbrev jVEv:=(m (-4) jVZ)
abbrev jVQQ:=(a jVM jVT)
abbrev jVEG:=(a (k 1) jVo)
abbrev jVBN:=(m (-2) jVf)
abbrev jVqD:=(a (a (a jVM jVc) jVL) jVBN)
abbrev jVBS:=(m 2 jVf)
abbrev jVCz:=(l (q jVd))
abbrev jVJ2:=(m (-2) jVAY)
abbrev jVBV:=(v 46)
abbrev jVBj:=(m (-1) jVBV)
abbrev jVDh:=(m 2 jVAY)
abbrev jVB3:=(m (-2) jVX)
abbrev jVBt:=(m 2 jVX)
abbrev jVDO:=(l (q jV3))
abbrev jVGD:=(m 2 jVA5)
abbrev jVOS:=(l (q jVBV))
abbrev jVZB:=(l (q jVAw))
abbrev jVqE:=(q (a (a jVAY jVAF) jVj))
abbrev jVhc:=(q (a jVGT jVBd))
abbrev jVqF:=(a (a (a jVAp jVm) (v 8)) (v 2))
abbrev jVQR:=(a (k 1) jVA3)
abbrev jVqG:=(o jVJI (q (a jVBT jVAZ)))
abbrev jVqH:=(o jVJI (q (a jVYV jVAb)))
abbrev jVZC:=(l (q jVBZ))
abbrev jVMz:=(a jVBE jVA8)
abbrev jVqI:=(a (a (a jVMz jVy) jVAE) jVBB)
abbrev jVTI:=(a (k 4) jVAv)
abbrev jVqJ:=(a (a (a jVTI jVa) jVAJ) jVBi)
abbrev jVQS:=(l (q (a jVX jVz)))
abbrev jVTJ:=(l (q (a jVm jVu)))
abbrev jVHR:=(m 2 jVBM)
abbrev jVGE:=(m (-2) jVBM)
abbrev jVOT:=(l (q (a jVE jVDf)))
abbrev jVEH:=(m 4 jVZ)
abbrev jVQT:=(a jVn jVc)
abbrev jVLs:=(a jVg jVc)
abbrev jVIg:=(l (o jVKl jVED))
abbrev jVOU:=(l (o (q jVHO) (q jVJ)))
abbrev jVAX:=(m 2 jVM)
abbrev jVAe:=(m (-2) jVM)
abbrev jVCo:=(m (-3) (v 3))
abbrev jVG3:=(m 3 jVK)
abbrev jVCi:=(m 3 (v 3))
abbrev jVIh:=(m (-3) jVK)
abbrev jVFX:=(m 3 jVL)
abbrev jVZD:=(a jV2 jVAb)
abbrev jVFE:=(m (-3) jVL)
abbrev jVDx:=(a jV2 jVb)
abbrev jVJS:=(a jV2 jVQ)
abbrev jVFo:=(a jV2 jVk)
abbrev jVAT:=(m 2 jVL)
abbrev jVAf:=(m (-2) jVL)
abbrev jVFF:=(m 3 jVc)
abbrev jVHS:=(m (-3) jVc)
abbrev jVJT:=(a jV2 jV3)
abbrev jVGc:=(a jV2 jVr)
abbrev jVQU:=(a (k 3) jVA)
abbrev jVDp:=(m (-3) (v 2))
abbrev jVQV:=(a jVBE (v 8))
abbrev jVC6:=(m 3 (v 2))
abbrev jVOV:=(a jV2 jVY)
abbrev jVD8:=(m (-3) jVM)
abbrev jVEi:=(m 3 jVM)
abbrev jVLt:=(a (k 1) (v 2))
abbrev jVM0:=(a jVAc jVH)
abbrev jVJU:=(m (-3) jVZ)
abbrev jVHT:=(m 3 jVZ)
abbrev jVEw:=(a (k 1) jVX)
abbrev jVTK:=(a (k 2) jVAJ)
abbrev jVFp:=(a jV2 jVo)
abbrev jVTL:=(m (-3) jVAY)
abbrev jVCp:=(a jV2 jVA)
abbrev jVCT:=(l (q jVV))
abbrev jVLu:=(a jVAa jVX)
abbrev jVGF:=(m (-4) jVf)
abbrev jVOW:=(a jVAc jVX)
abbrev jVM1:=(a (k 3) jVm)
abbrev jVFY:=(m 4 jVf)
abbrev jVTM:=(a (k 2) jVm)
abbrev jVOX:=(a jVAa jVu)
abbrev jVTN:=(l (q (a jVu jVm)))
abbrev jVQW:=(a (k 3) jVz)
abbrev jVTO:=(q (a jVz jVX))
abbrev jVDa:=(q jVl)
abbrev jVG4:=(a (k 1) jVE)
abbrev jVB9:=(m (-4) (v 9))
abbrev jVAj:=(m 2 jVc)
abbrev jVZE:=(l (q (a jVGa jVAj)))
abbrev jVEj:=(a (k 1) jVC)
abbrev jVLv:=(l (q (v 5)))
abbrev jVGd:=(a (k 1) jVW)
abbrev jVZF:=(l (q jVGd))
abbrev jVCI:=(m (-2) jVd)
abbrev jVBu:=(m 2 jVd)
abbrev jVOY:=(a jV3 jVw)
abbrev jVOZ:=(a jV5 jVd)
abbrev jVB5:=(l (q jVf))
abbrev jVIi:=(a (k 2) jVR)
abbrev jVB1:=(l (q jVS))
abbrev jVAV:=(m (-2) (v 3))
abbrev jVZG:=(a (v 4) jVw)
abbrev jVZH:=(l (q (a jV0 jVj)))
abbrev jVTP:=(l (q (a jV4 (v 0))))
abbrev jVCL:=(m 2 jVt)
abbrev jVTQ:=(l (q (a jVAC jVAW)))
abbrev jVCe:=(m (-2) jVt)
abbrev jVOa:=(m 4 (v 8))
abbrev jVB0:=(m 4 (v 9))
abbrev jVQX:=(a jVq jVI)
abbrev jVAn:=(m (-2) jVc)
abbrev jVIj:=(m (-4) (v 8))
abbrev jVEY:=(l (o (q jVFp) (q jVM)))
abbrev jVFq:=(a jV2 jVg)
abbrev jVHz:=(l (o (q jVFq) (q jVT)))
abbrev jVH0:=(m (-4) jVv)
abbrev jVIk:=(m 4 jVv)
abbrev jVqK:=(a (a (a jVL jVK) jVI) jVAs)
abbrev jVFG:=(a (k 1) jVO)
abbrev jVIl:=(a (k 2) jVAA)
abbrev jVZI:=(a (k 2) jVp)
abbrev jVqL:=(q (a (a jVd jVAJ) jVj))
abbrev jVCU:=(l (q jVW))
abbrev jVZJ:=(a (k 3) (v 2))
abbrev jVEx:=(l (q jVAC))
abbrev jVEy:=(a (k 1) jVU)
abbrev jVqM:=(q (a (a (v 8) jVR) jVAA))
abbrev jVhd:=(l (q (a jVEy jVAD)))
abbrev jVTR:=(l (q (a jVR jVAH)))
abbrev jVTS:=(a jVf jVA2)
abbrev jVQY:=(a jVp jVBD)
abbrev jVqN:=(o jVCW (q (a jVQY jVw)))
abbrev jVZK:=(a jVv jVw)
abbrev jVZL:=(a jV9 jVd)
abbrev jVGe:=(a (k 1) jVv)
abbrev jVQZ:=(l (q (a jVGe jVAi)))
abbrev jVZM:=(l (q (a jV9 jVAg)))
abbrev jVFr:=(a (k 1) jVV)
abbrev jVTT:=(l (q (a jVFr jVAe)))
abbrev jVhe:=(q (a jVEQ jVCa))
abbrev jVFZ:=(m 8 jVI)
abbrev jVqO:=(q (a (a (a (k 7) jVH) (v 3)) jVFZ))
abbrev jVIm:=(m (-8) jVL)
abbrev jVqP:=(q (a (a jVZ jV5) jVIm))
abbrev jVCj:=(q jVR)
abbrev jVqQ:=(o jVCj (o (q (a (v 8) jVR)) (q (a (a jVA jVU) jVAG))))
abbrev jVZN:=(a jVA jVl)
abbrev jVqR:=(q (a (a jVZN jVBt) jVt))
abbrev jVTU:=(a jVd jVm)
abbrev jVZO:=(a jVw jVX)
abbrev jVQa:=(l (q (a jVAD jVW)))
abbrev jVQb:=(l (q (a jVb jVf)))
abbrev jVLw:=(a (k 1) jV1)
abbrev jVKv:=(l (q jVLw))
abbrev jVJV:=(l (q (a (a jVX jVAF) jVj)))
abbrev jVZP:=(l (q (a (a jVm jV6) (v 0))))
abbrev jVZQ:=(a jVHJ jVAs)
abbrev jVZR:=(l (q (a jVGT jVAt)))
abbrev jVLx:=(a jVd jVR)
abbrev jVqS:=(q (a (a jVLx jVA) jV8))
abbrev jVZS:=(a jVw jVU)
abbrev jVqT:=(q (a (a jVZS (v 8)) jV7))
abbrev jVqU:=(a (a (a jVm jVn) (v 8)) (v 2))
abbrev jVqV:=(q (a (a jVqU jVK) (v 1)))
abbrev jVBo:=(l (q jVZ))
abbrev jVqW:=(q (a (a jVqU jVM) (v 1)))
abbrev jVZT:=(a jVA8 jVx)
abbrev jVhf:=(a (a jVZT jVAE) jVBB)
abbrev jVhg:=(a (a (a jVAv jVW) jVAJ) jVBi)
abbrev jVqX:=(a (a (a (a (v 4) jVm) jVAq) jVP) (v 8))
abbrev jVqY:=(a (a (a (a jVY jVX) jVA0) (v 3)) jVA)
abbrev jVZU:=(a (v 7) jVm)
abbrev jVqZ:=(a (a (a jVZU jVn) jV5) (v 8))
abbrev jVhh:=(l (o jVDW jVDd))
abbrev jVZV:=(l (q (a jVZ jVi)))
abbrev jVZW:=(l (q (a jVn jVh)))
abbrev jVhi:=(q (a jVt jVj))
abbrev jVZX:=(l (q (a jV1 (v 0))))
abbrev jVqa:=(q (a (a jVb jVBd) jVm))
abbrev jVqb:=(q (a (a jVO jVBn) jVX))
abbrev jVhj:=(q (a jV3 jV4))
abbrev jVZY:=(l (q (a jV5 jV0)))
abbrev jVZZ:=(m (-20) jVu)
abbrev jVqc:=(q (a (a (a (a (a (m 15 jVW) jVZZ) jVAE) jVDt) jVBt) jVAj))
abbrev jVqd:=(a (a (a jVBX jVz) (v 8)) (v 9))
abbrev jVGG:=(m 3 jVW)
abbrev jVJ3:=(m 8 jVc)
abbrev jVqe:=(a (a (a jVGG jVAJ) jVJ3) jVBf)
abbrev jVTV:=(m 6 jVc)
abbrev jVFs:=(m 4 jVW)
abbrev jVqf:=(a (a (a jVFs jVb) (v 8)) jVAj)
abbrev jVhk:=(q (a jVE5 jVCm))
abbrev jVGf:=(m (-8) jVI)
abbrev jVqg:=(q (a (a jVAV jVGf) jVa))
abbrev jVEk:=(m 8 jVL)
abbrev jVqh:=(q (a (a jVn jV3) jVEk))
abbrev jVqi:=(q (a (a (a (a (a jV2 jVA6) jVu) jVC) jVAn) jVy))
abbrev jVFa:=(l (o (q jVGc) (q jVc)))
abbrev jVH1:=(a jV2 jVR)
abbrev jVZa:=(a (k 4) jVJ)
abbrev jVZb:=(a jVBU jVG)
abbrev jVZc:=(a jVAc jVD)
abbrev jVLy:=(a (k 1) jVB)
abbrev jVZd:=(o (q jVZc) (q jVLy))
abbrev jVFt:=(a (k 1) jVg)
abbrev jVTW:=(a jVAc jVT)
abbrev jVKw:=(l (o (q jVFt) (q jVTW)))
abbrev jVqj:=(o (q (a jVBE jVD)) (q (a (k 3) jVB)))
abbrev jVZe:=(o (q (a (k 5) jVe)) (q (a jVBm (v 1))))
abbrev jVDq:=(a jV2 jVC)
abbrev jVDy:=(l (o (q jVDq) (q (v 9))))
abbrev jVhl:=(o (q (a jVCN jVH)) (q (a (k 6) (v 2))))
abbrev jVqk:=(o (q (a jVEW jVE)) (q (a jVF8 (v 5))))
abbrev jVTX:=(o (q jVQU) (q jVQV))
abbrev jVZf:=(o (q (a (k 5) jVg)) (q (a jVBm jVT)))
abbrev jVLz:=(k (-32))
abbrev jVql:=(o (q (a (k 46) jVb)) (q (a (k (-47)) jVO)))
abbrev jVOb:=(k (-44))
abbrev jVQc:=(a (k 2) jVN)
abbrev jVKx:=(l (o (q jVQc) (q (a jVAa jVI))))
abbrev jVZg:=(a (a (k 3) jVH) (v 3))
abbrev jVM2:=(k (-50))
abbrev jVL0:=(k (-38))
abbrev jVDb:=(q jVr)
abbrev jVGg:=(a jV2 jVc)
abbrev jVH2:=(q jVGg)
abbrev jVEI:=(l (o jVDb jVH2))
abbrev jVG5:=(l (o (q jVDk) (q jVJO)))
abbrev jVTY:=(o (q (a (k 5) jVN)) (q (a jVBm jVI)))
abbrev jVJW:=(k (-35))
abbrev jVqm:=(o (q (a (k 34) jVF)) (q (a jVJW (v 7))))
abbrev jVZh:=(a jVAc (v 2))
abbrev jVQd:=(a (k 1) jVH)
abbrev jVqn:=(o (q (a jVEN jVg)) (q (a jVET jVT)))
abbrev jVTZ:=(o (q (a (k 4) jVA)) (q (a jVBU (v 8))))
abbrev jVH3:=(k (-33))
abbrev jVQe:=(o (q (a (k 2) jVk)) (q (a jVAa jVL)))
abbrev jVhm:=(o (q (a (k 7) jVN)) (q (a jVBc jVI)))
abbrev jVTa:=(a (k 4) jVH)
abbrev jVTb:=(a jVBU (v 2))
abbrev jVTc:=(a (k 2) jVH)
abbrev jVTd:=(a jVAa (v 2))
abbrev jVqo:=(o (q (a (k 48) jVF)) (q (a (k (-49)) (v 7))))
abbrev jVHU:=(a (k 1) jVr)
abbrev jVZi:=(a jVAc jVc)
abbrev jVH4:=(l (o (q jVHU) (q jVZi)))
abbrev jVZj:=(a (k 2) jVr)
abbrev jVJX:=(l (o (q jVZj) (q (a jVAa jVc))))
abbrev jVQf:=(o (q (a (k 8) jVN)) (q (a jVCS jVI)))
abbrev jVTe:=(a jVQd (v 3))
abbrev jVTf:=(a jVZh jVP)
abbrev jVZk:=(a (k 3) jVk)
abbrev jVZl:=(o (q jVZk) (q (a jVBE jVL)))
abbrev jVZm:=(o (q (a jVEN jVN)) (q (a jVET jVI)))
abbrev jVKy:=(k (-36))
abbrev jVOc:=(k (-41))
abbrev jVqp:=(o (q (a jVC3 jVN)) (q (a jVD2 jVI)))
abbrev jVZn:=(o (q (a (k 5) jVk)) (q (a jVBm jVL)))
abbrev jVqq:=(o (q (a (k 17) jVN)) (q (a jVF7 jVI)))
abbrev jVZo:=(o (q (a (k 6) jVk)) (q (a jVCN jVL)))
abbrev jVqr:=(o (q (a (k 20) jVN)) (q (a jVG2 jVI)))
abbrev jVJY:=(k (-42))
abbrev jVOd:=(k (-43))
abbrev jVqs:=(o (q (a (k 229) jVR)) (q (a (k (-230)) jVU)))
abbrev jVGh:=(m (-3) jVT)
abbrev jVFb:=(m 3 jVT)
abbrev jVZp:=(o (q (a (k 21) jVN)) (q (a jVJM jVI)))
abbrev jVZq:=(a jVBc jVL)
abbrev jVhn:=(o (q (a (k 7) jVk)) (q jVZq))
abbrev jVqt:=(o (q (a jVDK jVD)) (q (a (k 9) jVB)))
abbrev jVqu:=(o (q (a jVD3 jVJ)) (q (a jVD4 jVG)))
abbrev jVho:=(o (q (a (k 4) jVg)) (q (a jVBU jVT)))
abbrev jVTg:=(o (q (a (k 2) jVo)) (q (a jVAa jVM)))
abbrev jVTh:=(o (q (a jVET jVD)) (q (a jVEN jVB)))
abbrev jVOe:=(a jVAc jVM)
abbrev jVGi:=(l (o (q jVEG) (q jVOe)))
abbrev jVG6:=(a jV2 jV9)
abbrev jVZr:=(o (q (a (k 13) jVN)) (q (a jVFm jVI)))
abbrev jVqv:=(o (q (a (k 81) jVJ)) (q (a (k (-82)) jVG)))
abbrev jVhp:=(l (o (q (a (k 19) jVN)) (q (a jVJz jVI))))
abbrev jVZs:=(a jVDV jVJ)
abbrev jVZt:=(a jVD jVG)
abbrev jVJZ:=(a (k 1) (v 8))
abbrev jVhq:=(a (a jVX jV1) jVG)
abbrev jVM3:=(a (k 3) jVb)
abbrev jVGH:=(m (-4) jVh)
abbrev jVKz:=(m (-8) jVK)
abbrev jVCH:=(l (q jVO))
abbrev jVM4:=(l (q (a jVAD jVU)))
abbrev jVTi:=(a (k 1) jV4)
abbrev jVOf:=(l (q jVTi))
abbrev jVZu:=(l (q (a (a jVd jVAF) jVj)))
abbrev jVqw:=(q (a (a jVw jV6) (v 0)))
abbrev jVqx:=(q (a (a jVt jV9) jVJ))
abbrev jVqy:=(a (a (a jVw jVl) (v 8)) (v 2))
abbrev jVIn:=(a jVAc (v 8))
abbrev jVQg:=(a (k 1) jV9)
abbrev jVEz:=(q jVy)
abbrev jVhr:=(q (a jVAR jVAO))
abbrev jVIo:=(m 3 jVU)
abbrev jVH5:=(m 8 jVZ)
abbrev jVGI:=(m 4 jVU)
abbrev jVGj:=(m 4 jVh)
abbrev jVIp:=(m 8 jVK)
abbrev jVZv:=(a (k 7) jVm)
abbrev jVM5:=(a jV2 jVd)
abbrev jVM6:=(q jVM5)
abbrev jVCk:=(q jVg)
abbrev jVG7:=(a jV2 jVT)
abbrev jVJ4:=(q jVG7)
abbrev jVJ5:=(l (o jVCk jVJ4))
abbrev jVH6:=(a (k 1) jVb)
abbrev jVJ6:=(a jVAc jVO)
abbrev jVOg:=(k (-34))
abbrev jVqz:=(o (q (a jVD2 jVH)) (q (a jVC3 (v 2))))
abbrev jVZw:=(o (q (a jVEN jVi)) (q (a jVET jVh)))
abbrev jVq0:=(o (q (a (k 17) jVl)) (q (a jVF7 jVS)))
abbrev jVq1:=(o (q (a (k 13) jVi)) (q (a jVFm jVh)))
abbrev jVM7:=(l (o (q (a (k 2) jVq)) (q (a jVAa jVK))))
abbrev jVq2:=(o (q (a (k 8) jVk)) (q (a jVCS jVL)))
abbrev jVq3:=(o (q (a (k 4) jVi)) (q (a jVBU jVh)))
abbrev jVhs:=(l (o (q (a jVD3 jVi)) (q (a jVD4 jVh))))
abbrev jVq4:=(o (q (a (k 17) jVi)) (q (a jVF7 jVh)))
abbrev jVOh:=(l (o (q (a (k 3) jVq)) (q (a jVBE jVK))))
abbrev jVq5:=(o (q (a (k 4) jVq)) (q (a jVBU jVK)))
abbrev jVq6:=(o (q (a (k 13) jVk)) (q (a jVFm jVL)))
abbrev jVht:=(l (o (q (a jVC3 jVk)) (q (a jVD2 jVL))))
abbrev jVOi:=(l (o (q (a (k 5) jVq)) (q (a jVBm jVK))))
abbrev jVHV:=(a jV2 jVP)
abbrev jVq7:=(o (q (a (k 17) jVk)) (q (a jVF7 jVL)))
abbrev jVhu:=(l (o (q jVT) (q jVFq)))
abbrev jVq8:=(o (q (a (k 6) jVq)) (q (a jVCN jVK)))
abbrev jVq9:=(o (q (a (k 7) jVq)) (q (a jVBc jVK)))
abbrev jVJ7:=(k (-31))
abbrev jVrA:=(o (q (a jVEN jVk)) (q (a jVET jVL)))
abbrev jVrB:=(o (q (a jVBE jVo)) (q (a (k 3) jVM)))
abbrev jVrC:=(o (q (a (k 41) jVi)) (q (a jVJY jVh)))
abbrev jVrD:=(o (q (a (k 23) jVk)) (q (a jVGY jVL)))
abbrev jVrE:=(o (q (a jVEV jVk)) (q (a jVFS jVL)))
abbrev jVhv:=(l (o (q (a jVEN jVq)) (q (a jVET jVK))))
abbrev jVK0:=(m (-3) jVh)
abbrev jVJ8:=(m 3 jVh)
abbrev jVhw:=(q (a jVR jVAG))
abbrev jVGk:=(m (-3) jVa)
abbrev jVOj:=(m 3 jVa)
abbrev jVZx:=(m (-7) jVL)
abbrev jVQh:=(o jVLl jVFV)
abbrev jVAr:=(m 2 (v 3))
abbrev jVJ9:=(a jV2 jVt)
abbrev jVL1:=(a jV2 jV7)
abbrev jVZy:=(a (k 2) jVU)
abbrev jVL2:=(m (-5) jVW)
abbrev jVZz:=(a jVAa jVR)
abbrev jVOk:=(m 5 jVW)
abbrev jVOl:=(a (k 1) jVj)
abbrev jVrF:=(b 1 (l (q (a jVOl jV7))) (b 2 (l (q (a (a (a (a (a (k 6) jVAr) jVY) (v 0)) (v 1)) (v 5)))) (l (q (a (a (a (a (a jVBc jVAV) (v 4)) jVe) jV8) jVE)))))
abbrev jVQi:=(l (q (a jVg jV6)))
abbrev jVhx:=(o jVCh (q (a (a jVn jVAz) jVR)))
abbrev jVhy:=(q (a jVh jVCa))
abbrev jVhz:=(q (a (a (a jVh jVAo) jVF) jVK))
abbrev jVh0:=(q (a jVi jVCm))
abbrev jVh1:=(a (a (a jVi jVAz) (v 7)) jVq)
abbrev jVTj:=(l (q (a jVS jVi)))
abbrev jVQj:=(q (a jVl jVh))
abbrev jVQk:=(o (q (a jVl (v 7))) jVQj)
abbrev jVZ0:=(a (k 1) jVe)
abbrev jVZ1:=(l (q (a (a jVZ0 jVH) jVAG)))
abbrev jVZ2:=(l (q (a (v 3) jVAD)))
abbrev jVTk:=(l (q (a (v 7) jVAP)))
abbrev jVOm:=(l (q (a jVD5 jVAL)))
abbrev jVCJ:=(l (q jVK))
abbrev jVh2:=(a (a (a (v 7) jVK) jVA6) jV9)
abbrev jVQl:=(l (q (a (a (a jVF jVq) jVBX) jVv)))
abbrev jVQm:=(l (q (a (a jVU jVx) jVAf)))
abbrev jVrG:=(q (a (a jVR jVW) jVAT))
abbrev jVB2:=(l (q jVT))
abbrev jVQn:=(l (q (a jVAF jVM)))
abbrev jVQo:=(l (q (a jVr jVZ)))
abbrev jVK1:=(l (q jVQg))
abbrev jVQp:=(l (q (a (a jVW jVAJ) jVj)))
abbrev jVQq:=(l (q (a jVb jVS)))
abbrev jVCA:=(l (q jVL))
abbrev jVOn:=(l (q (a (a (a jVAu jVo) jVAk) jVBY)))
abbrev jVOo:=(l (q (a (a (a jVAl jVM) jVAh) jVCO)))
abbrev jVQr:=(l (q (a (a (a (a jVZT jVAf) jVc) jVAk) jVBY)))
abbrev jVQs:=(l (q (a (a (a (a (a (v 3) jVx) jVAf) jVH) (v 7)) jVBR)))
abbrev jVrH:=(q (a (a (a (a (a jVP jVW) jVAT) (v 2)) jVF) jVBs))
abbrev jVQt:=(l (q (a (a (a (a (a (v 6) jVx) jVk) jVs) (v 7)) (v 1))))
abbrev jVrI:=(q (a (a (a (a (a jVQ jVW) jVL) jVV) jVF) jVe))
abbrev jVK2:=(l (o (q jVY) (q jVE)))
abbrev jVZ3:=(l (q (a jVv jVj)))
abbrev jVL3:=(l (q (a jV9 (v 0))))
abbrev jVL4:=(l (q (a jVV jVm)))
abbrev jVZ4:=(l (q (a jVP jVAH)))
abbrev jVQu:=(a jVAc (v 6))
abbrev jVJa:=(a (k 1) jVY)
abbrev jVh3:=(l (o (q jVQ) (o (q jVQu) (q jVJa))))
abbrev jVrJ:=(a (a (a (a (a (a jVFp (v 8)) jVA6) jVF) jVAL) jVs) jV7)
abbrev jVKA:=(a jV2 jVe)
abbrev jVL5:=(l (o (q jVKA) (q (v 1))))
abbrev jVK3:=(a jV2 jVF)
abbrev jVDP:=(m (-3) (v 1))
abbrev jVBF:=(m 3 (v 1))
abbrev jVZ5:=(o (q (a jVEE jVx)) (q (a jVN jVW)))
abbrev jVrK:=(o (q (a (a (a (a (a (a jVKA (v 2)) jVD) jVL) jVW) jVF) jVJ)) (q (a (a (a (a (a jVYx jVB) jVk) jVx) (v 7)) jVG)))
abbrev jVZ6:=(b 1 jVQi (l jVhx))
abbrev jVZ7:=(o (q (a jVF5 jVCm)) (q jVh1))
abbrev jVTl:=(l (q (a jVO jVBY)))
abbrev jVh4:=(l (o jVCh (q (a (a jVn jVAz) jVp))))
abbrev jVh5:=(a (a (a (v 7) jVK) jVA4) jVs)
abbrev jVh6:=(a (a (a jVF jVq) jVBI) jVV)
abbrev jVh7:=(q (a (a jVf jVb) jVAf))
abbrev jVTm:=(a jVp jVO)
abbrev jVH7:=(a (k 1) jVs)
abbrev jVL6:=(l (q jVH7))
abbrev jVh8:=(a (a jVO jVAJ) jVj)
abbrev jVrL:=(q (a (a jVb jVAE) (v 0)))
abbrev jVh9:=(q (a jVR jVS))
abbrev jVOp:=(l jVh9)
abbrev jVTn:=(l (q (a jVEy jVBB)))
abbrev jViA:=(q (a jVU jVBY))
abbrev jVrM:=(a (a (a jVBE jVAu) jVo) jVAk)
abbrev jVrN:=(a (a (a (k 4) jVAl) jVM) jVAh)
abbrev jViB:=(a (a (a (a (a jVA8 jVb) jVAf) jVc) jVAk) jVBY)
abbrev jViC:=(q (a (a (a (a (a (v 3) jVb) jVAf) jVH) (v 7)) jVBR))
abbrev jVrO:=(q (a (a (a (a (a jVP jVO) jVAT) (v 2)) jVF) jVBs))
abbrev jVrP:=(q (a (a (a (a (a (v 6) jVb) jVk) jVm) (v 7)) (v 1)))
abbrev jVrQ:=(q (a (a (a (a (a jVQ jVO) jVL) jVX) jVF) jVe))
abbrev jVrR:=(o (q (a (v 5) jVY)) (q (v 5)))
abbrev jVZ8:=(l (q (a jVV jVj)))
abbrev jVTo:=(l (q (a jVs (v 0))))
abbrev jVZ9:=(l (q (a jVAA jVv)))
abbrev jVaA:=(a jVEE jVb)
abbrev jVaB:=(a jVN jVO)
abbrev jVQv:=(a jV2 (v 1))
abbrev jVQw:=(l (q (a jVr jVAE)))
abbrev jVaC:=(a jVT jVAn)
abbrev jVaD:=(a jVg jVAj)
abbrev jVrS:=(q (a (a jVAa jVZ) jVCs))
abbrev jVQx:=(a jVAc jVZ)
abbrev jVaE:=(a (k 3) jVn)
abbrev jVOq:=(q (a jVaE jVCM))
abbrev jVTp:=(a (k 2) jVn)
abbrev jVrT:=(a (a (a jVTp jVAj) (v 6)) jVk)
abbrev jVOr:=(a jVAa jVh)
abbrev jVaF:=(l (q (a jVh jVn)))
abbrev jVOs:=(a (k 3) jVi)
abbrev jVaG:=(q (a jVi jVZ))
abbrev jVrU:=(o (q (a jVOs (v 6))) jVaG)
abbrev jVQy:=(l (q (a (v 6) jVAD)))
abbrev jVGJ:=(a (k 1) jVQ)
abbrev jVQz:=(l (q (a jVGJ jVAH)))
abbrev jVrV:=(q (a (a (a jVQ jVk) jVBX) jVv))
abbrev jVCP:=(l (q jVc))
abbrev jViD:=(q (a jVTK jVK))
abbrev jVrW:=(q (a (a (k 2) jVo) jVT))
abbrev jVrX:=(q (a (a jVW jVAh) jVj))
abbrev jVQ0:=(q (a jVb jVh))
abbrev jVEl:=(l (q jVI))
abbrev jViE:=(q (a jV9 jVS))
abbrev jViF:=(a (a jVAl jVK) jVAy)
abbrev jVL7:=(a jVAc jVh)
abbrev jVrY:=(a (a (a jVL7 jVAo) jVF) jVK)
abbrev jVOt:=(a (k 2) jVi)
abbrev jViG:=(l (o (q (a jVOs jVCm)) (q (a (a (a jVOt jVAz) (v 7)) jVq))))
abbrev jVTq:=(a jVAa jVS)
abbrev jVaH:=(a (k 3) jVl)
abbrev jViH:=(l (o (q (a jVaH (v 7))) jVQj))
abbrev jVL8:=(a (k 1) jVK)
abbrev jViI:=(q (a (a (k 2) jVAF) jVM))
abbrev jViJ:=(q (a jVZj jVZ))
abbrev jVL9:=(l (o (q jVOV) jVOL))
abbrev jVTr:=(o (q jVDx) (q jVO))
abbrev jVaI:=(a jVF jVAL)
abbrev jVaJ:=(a jVFB jVAP)
abbrev jVQ1:=(a jVAc jVo)
abbrev jVOu:=(a (k 1) jVM)
abbrev jViK:=(o (q jVQ1) (q jVOu))
abbrev jVaK:=(o (q (a (k 3) jVr)) (q (a jVBE jVc)))
abbrev jVaL:=(o (q (a (k 2) jVe)) (q (a jVAa (v 1))))
abbrev jVaM:=(a jVFB jVN)
abbrev jVaN:=(a jVF jVI)
abbrev jVTs:=(l (q (a jVJa jVAG)))
abbrev jViL:=(l (q (a (a (a (a jVG4 jVL) jVs) jVBs) jVAH)))
abbrev jVrZ:=(b 7 (b 6 jVTs jViL) (b 8 jVOm (b 9 jVLh jVCJ)))
abbrev jViM:=(q (a (v 2) jVM))
abbrev jVaO:=(l (q (a (a (a (a (a jVAv jVW) jVAT) jVr) jVAh) jVCO)))
abbrev jVaP:=(l (q (a (a jVAA (v 5)) jVf)))
abbrev jVaQ:=(l (q (a (a (a (a (a (v 5) jVk) jVV) jVBR) jVAD) jVf)))
abbrev jVra:=(a (a (a (a (a jVFp jVc) jVAE) jVx) (v 7)) jVAP)
abbrev jVFc:=(a jV2 jVE)
abbrev jVrb:=(o (q (a (a (a (a (a jVFc jVL) (v 4)) jVW) jVr) jVA)) (q (a (a (a (a (a (v 5) jVk) jVY) jVx) jVc) (v 8))))
abbrev jVTt:=(a jVx (v 8))
abbrev jVIq:=(a jV2 (v 4))
abbrev jVaR:=(a jVAc (v 4))
abbrev jVrc:=(a (a (a (a (a (a jVBm jVo) jVc) jVAE) jVx) (v 7)) jVAP)
abbrev jVTu:=(a (k 1) (v 1))
abbrev jVrd:=(q (a (a jVTu jVB) jVI))
abbrev jVTv:=(a jVAc jVe)
abbrev jVre:=(q (a (a jVTv jVD) jVN))
abbrev jVaS:=(a jVAc jVJ)
abbrev jVTw:=(a (k 1) jVG)
abbrev jViN:=(o (q jVaS) (q jVTw))
abbrev jViO:=(l (q (a (a jVO jVA6) jVu)))
abbrev jVaT:=(o jVDJ (q (a (a jVb jVBX) jVz)))
abbrev jVM8:=(l (q (a jVGd jVAA)))
abbrev jVMA:=(l (q (a jVx jVAG)))
abbrev jVTx:=(l (q (a (a (a jVU jVz) jVB) (v 8))))
abbrev jVaU:=(o jVCj (q (a (a (a jVR jVu) jVD) jVA)))
abbrev jVTy:=(l (q (a jVEy jVAP)))
abbrev jVaV:=(q (a jVR jVAL))
abbrev jVrf:=(b 8 (l jVaU) (b 9 jVTy (l jVaV)))
abbrev jViP:=(q (a (a (a jVf jVz) jVB) jVh))
abbrev jViQ:=(o jVCW (q (a (a (a jVp jVu) jVD) jVi)))
abbrev jVGl:=(a (k 1) jVf)
abbrev jVaW:=(l (q (a jVGl jVAf)))
abbrev jVrg:=(b 14 jVaW (l (q (a jVp jVAT))))
abbrev jVTz:=(l (q (a jV9 jVT)))
abbrev jVaX:=(l (q (a jV9 jVZ)))
abbrev jViR:=(q (a jVv jVg))
abbrev jVT0:=(o jViR (q (a jVv jVn)))
abbrev jVrh:=(b 16 jVTz (b 17 jVaX (l jVT0)))
abbrev jVT1:=(l (q (a (a jVZ jV1) jVAi)))
abbrev jVDc:=(a (v 3) jVY)
abbrev jVT2:=(l (q (a jVDc (m (-32) jVM))))
abbrev jVBe:=(l (q jVh))
abbrev jVT3:=(a (v 8) jVh)
abbrev jVri:=(q (a (a jVT3 jVBp) jVw))
abbrev jVM9:=(a jVA jVi)
abbrev jVT4:=(l (q (a (a jVM9 jVBl) jVd)))
abbrev jVaY:=(a jVu jVs)
abbrev jVT5:=(l (q (a jVaY jVAo)))
abbrev jVaZ:=(a jVz jVV)
abbrev jVQ2:=(l (q (a jVaZ jVAz)))
abbrev jVT6:=(l (q (a jVx jVBd)))
abbrev jViS:=(q (a jVl jVO))
abbrev jVK4:=(a (k 1) jVw)
abbrev jVK5:=(l (q jVK4))
abbrev jVA9:=(l (q (v 0)))
abbrev jVMB:=(l (q (a (a jVV jVAF) jVj)))
abbrev jVT7:=(l (q (a (a jVs jV6) (v 0))))
abbrev jVaa:=(a jVH (v 9))
abbrev jVT8:=(l (q (a jVaa jVA0)))
abbrev jVQ3:=(q (a (a jVu jVx) jVD))
abbrev jViT:=(o jVQ3 (q (a (a (a jVu jVx) jVA) jVAV)))
abbrev jViU:=(l (o jVQ3 (q (a (a (a jVz jVW) (v 8)) jVAr))))
abbrev jVT9:=(l (q (a (a (a (a (a jVs jVg) (v 8)) (v 3)) jVI) (v 2))))
abbrev jViV:=(l (o jVCk (q (a jVTt jV7))))
abbrev jVUA:=(l (q (a (a (a (a (a jVAx jVs) jVAo) jVS) jVAE) jVBA)))
abbrev jVab:=(a jVAy jVV)
abbrev jVUB:=(l (q (a (a (a (a jVab jVAz) jVl) jVAJ) jVBC)))
abbrev jVrj:=(a (a (a (v 5) jVs) jVAo) jVY)
abbrev jVUC:=(l (q (a (a jVrj (v 8)) jVAr)))
abbrev jVrk:=(a (a (a jVE jVV) jVAz) (v 4))
abbrev jVUD:=(l (q (a (a jVrk jVA) jVAV)))
abbrev jVQ4:=(a (v 7) jVs)
abbrev jVUE:=(l (q (a (a (a (a jVQ4 jVg) jVy) (v 8)) (v 3))))
abbrev jVHW:=(l (o (q (a (v 5) jVF)) jVhC))
abbrev jVHX:=(l (o jVhD jVhE))
abbrev jVQ5:=(o jVCh (q jVt))
abbrev jVQ6:=(o jVCh jVDA)
abbrev jViW:=(q (a (a (a jVg (v 3)) jVL) (v 1)))
abbrev jVUF:=(l (q (a (a jVC jVB8) (v 1))))
abbrev jVUG:=(l (q (a (a jVn jVt) jVAg)))
abbrev jVD9:=(a jVP (v 4))
abbrev jVUH:=(m 32 jVM)
abbrev jVUI:=(l (q (a jVD9 jVUH)))
abbrev jVUJ:=(l (q (a jVCs jVX)))
abbrev jVH8:=(a jV2 jVS)
abbrev jViX:=(q (a (a (a (a (a jVH8 (v 9)) jVs) jVAD) jVe) (m (-5) jVX)))
abbrev jVrl:=(o (q (a (k 21) jVD)) (q (a jVJM jVB)))
abbrev jViY:=(l (o (q (a jVDv jVD)) (q (a jVFR jVB))))
abbrev jVUK:=(o (q (a jVTp jVCM)) jVrS)
abbrev jVac:=(o jVDN jVLq)
abbrev jVad:=(o (q (a (k 7) jVg)) (q (a jVBc jVT)))
abbrev jVrm:=(o (q (a jVHM jVAG)) (q (a jVW jVAA)))
abbrev jVrn:=(o (q (a (k 4) jVm)) (q (a jVBU jVX)))
abbrev jVro:=(q (a (a jVJK (v 8)) jV7))
abbrev jVrp:=(o (q (a jVn jVCM)) (q (a jVOH jVCs)))
abbrev jVIr:=(a (k 1) jVl)
abbrev jVQ7:=(a jVAc jVS)
abbrev jVae:=(o (q jVIr) (q jVQ7))
abbrev jVNA:=(l (o (q jVHV) (q (v 3))))
abbrev jVrq:=(o (q (a jVOd jVY)) (q (a (k 42) (v 4))))
abbrev jVaf:=(o (q jVEg) (q jVV))
abbrev jVag:=(o (q (a jVD3 jVg)) (q (a jVD4 jVT)))
abbrev jVrr:=(o (q (a (k 6) jVD)) (q (a jVCN jVB)))
abbrev jVrs:=(o (q (a (k 4) jVl)) (q (a jVBU jVS)))
abbrev jVFu:=(a (k 1) jVn)
abbrev jVMC:=(l (o (q jVFu) (q jVQx)))
abbrev jVah:=(a (k 2) jVP)
abbrev jVai:=(a jVAa (v 3))
abbrev jVaj:=(o (q jVah) (q jVai))
abbrev jVrt:=(b 1 jVCH (b 2 jViO (l jVaT)))
abbrev jVak:=(o (q (a (k 3) jVe)) (q (a jVBE (v 1))))
abbrev jVNB:=(a jVAc jVV)
abbrev jVal:=(o (q jVH7) (q jVNB))
abbrev jVru:=(o (q (a jVD4 jVP)) (q (a jVD3 (v 3))))
abbrev jVIs:=(a (k 1) jVm)
abbrev jVrv:=(o (q (a (k 16) jVD)) (q (a jVFn jVB)))
abbrev jVrw:=(a (a (a jVGl jVz) jVB) jVh)
abbrev jVrx:=(a (a (a jVFl jVu) jVD) jVi)
abbrev jVK6:=(l (q jVId))
abbrev jVUL:=(a (k 2) jVl)
abbrev jVGm:=(a jV2 jVu)
abbrev jVry:=(a (a (a jVGm jVx) jVA) jVAV)
abbrev jVFd:=(a (k 1) jVz)
abbrev jVrz:=(a (a (a jVFd jVW) (v 8)) jVAr)
abbrev jVr0:=(a (a (a jVFt (v 3)) jVL) (v 1))
abbrev jVr1:=(q (a (a (a (a (a jVTq (v 9)) jVs) jVAD) jVe) (m (-5) jVX)))
abbrev jVFH:=(a jV2 (v 6))
abbrev jVQ8:=(o (q jVQ) (q jVFH))
abbrev jVKB:=(a jVAa jVU)
abbrev jVEJ:=(a jV2 (v 5))
abbrev jVam:=(a (k 1) (v 3))
abbrev jViZ:=(o (q (a jVAc jVP)) (q jVam))
abbrev jVr2:=(o (q (a (k 2) jVQ)) (q (a jVAa (v 6))))
abbrev jVQ9:=(a jVAc (v 7))
abbrev jVUM:=(o (q jVD5) (q jVQ9))
abbrev jVr3:=(o (q (a jVFl jVAT)) (q (a jVf jVAf)))
abbrev jVr4:=(o (q (a (a (a (a (a (a (a (a (a (a (k 1) jVAV) jVQ) jVA) jVG) jVAj) jVT) jVl) jVv) jVV) jVBt)) (q (a (a (a (a (a (a (a (a (a (a jVAc jVAr) (v 6)) (v 8)) jVJ) jVAn) jVg) jVS) jV9) jVs) jVB3)))
abbrev jVOv:=(a (k 2) jVD)
abbrev jVNC:=(a jVAa jVB)
abbrev jVND:=(l (o (q jVOv) (q jVNC)))
abbrev jVan:=(a (k 2) jVJ)
abbrev jVUN:=(a jVAa jVG)
abbrev jVia:=(o (q jVan) (q jVUN))
abbrev jVUO:=(a (k 3) jVJ)
abbrev jVUP:=(a jVBE jVG)
abbrev jVHY:=(a (k 1) jVp)
abbrev jVRA:=(a jVAc jVf)
abbrev jVr5:=(o (q jVaE) (q (a jVBE jVZ)))
abbrev jVCf:=(l (o (q jVFo) (q jVL)))
abbrev jVao:=(o (q (a (k 3) jVN)) (q (a jVBE jVI)))
abbrev jVr6:=(o (q (a jVH1 jVAL)) (q (a jVU jVAP)))
abbrev jVr7:=(o (q (a (k 2) jVj)) (q (a jVAa (v 0))))
abbrev jVib:=(o (q (a jVAa jVP)) (q (a (k 2) (v 3))))
abbrev jVMD:=(a (k 3) jVs)
abbrev jVUQ:=(a jVBE jVV)
abbrev jVr8:=(o (q (a jVC3 jVe)) (q (a jVD2 (v 1))))
abbrev jVr9:=(o (q (a (k 7) jVA)) (q (a jVBc (v 8))))
abbrev jVsA:=(o (q (a jVEN jVR)) (q (a jVET jVU)))
abbrev jVsB:=(o (q (a jVD3 jVR)) (q (a jVD4 jVU)))
abbrev jVap:=(o (q (a (k 2) jVA)) (q (a jVAa (v 8))))
abbrev jVic:=(q (a jVHQ jVAP))
abbrev jVaq:=(a jVz jVAL)
abbrev jVFe:=(a (k 1) jV0)
abbrev jVDr:=(m (-16) jVM)
abbrev jVKC:=(a jVD5 jVQ)
abbrev jVid:=(q (a jVD5 jVAz))
abbrev jVar:=(a (a (k 63) jVY) (v 5))
abbrev jVFI:=(m (-4) jVW)
abbrev jVEZ:=(q jV5)
abbrev jVIt:=(l (q jVB))
abbrev jVas:=(a jVD jV9)
abbrev jVie:=(q (a jVAP jVV))
abbrev jVNE:=(a jVP jVG)
abbrev jVat:=(a jVAU jVR)
abbrev jVau:=(a jVAd jVAO)
abbrev jVCg:=(m 4 (v 5))
abbrev jVav:=(a jVz jVB)
abbrev jVK7:=(l (q jVA3))
abbrev jVBk:=(m 4 (v 4))
abbrev jVBq:=(m (-4) (v 4))
abbrev jVME:=(l (o (q (a (v 7) jVA)) (q (v 7))))
abbrev jVNF:=(l (o (q (a (v 6) jVC)) (q (a (v 6) jVA))))
abbrev jVK8:=(l (o (q (a (v 8) jVQ)) (q (a (v 8) jVC))))
abbrev jVK9:=(l (q (a jVJ (v 1))))
abbrev jVLA:=(l (q (a (v 1) jVG)))
abbrev jVUR:=(m 6 jVV)
abbrev jVIu:=(m (-4) jVX)
abbrev jVFv:=(m (-2) jVAQ)
abbrev jVOw:=(m 11 jVG)
abbrev jVOx:=(m (-4) jVAK)
abbrev jVDQ:=(a jVY (v 5))
abbrev jVKD:=(m 16 jVM)
abbrev jVH9:=(a (v 7) (v 6))
abbrev jVsC:=(q (a (a jVH9 jVAn) jVAb))
abbrev jVRB:=(a jVC (v 8))
abbrev jVKE:=(m (-3) jVX)
abbrev jVUS:=(a (m 7 jVV) jVKE)
abbrev jVLB:=(m (-6) jVAQ)
abbrev jVsD:=(a (m 38 jVV) (m (-21) jVX))
abbrev jVaw:=(m (-43) jVAQ)
abbrev jVOy:=(m (-10) jVG)
abbrev jVFJ:=(m 38 (v 1))
abbrev jVLC:=(m (-31) (v 4))
abbrev jVRC:=(m 5 jVV)
abbrev jVNG:=(m (-4) jVAQ)
abbrev jVG8:=(m 3 jVG)
abbrev jVUT:=(m 3 jVAK)
abbrev jVDz:=(m 6 (v 1))
abbrev jVUU:=(m 4 jVAb)
abbrev jVMF:=(m (-8) jVX)
abbrev jVRD:=(m 16 jVK)
abbrev jVGK:=(m 10 (v 1))
abbrev jVMG:=(m (-12) (v 4))
abbrev jVUV:=(m 4 jVA3)
abbrev jVNH:=(m (-8) jVV)
abbrev jVHZ:=(m 4 jVX)
abbrev jVOz:=(m (-6) (v 1))
abbrev jVO0:=(m 5 (v 4))
abbrev jVIv:=(a (k 1) jVi)
abbrev jVsE:=(o (q (a jVL7 jVA7)) (q (a jVIv jVBO)))
abbrev jVNI:=(a jV2 jVAR)
abbrev jVEm:=(m (-3) (v 5))
abbrev jVNJ:=(m (-2) jVA3)
abbrev jVFw:=(m 3 (v 5))
abbrev jVG9:=(m 2 jVA3)
abbrev jVsF:=(o (q (a jVF jVAz)) (q (a jVFB jVAo)))
abbrev jVLD:=(a jVIq jVE)
abbrev jVIw:=(m (-3) jVW)
abbrev jVsG:=(o (q (a jVD3 jVp)) (q (a jVD4 jVf)))
abbrev jVMH:=(q jVH8)
abbrev jVIA:=(l (q jVAQ))
abbrev jVDR:=(m (-2) jV0)
abbrev jVBw:=(v 52)
abbrev jVKF:=(q jVAm)
abbrev jVC0:=(m 2 jV0)
abbrev jVC7:=(m (-1) jVBw)
abbrev jVUW:=(a (k 1) jVBM)
abbrev jVax:=(a (k 1) jVA5)
abbrev jVGn:=(m (-4) jV0)
abbrev jVUX:=(a jV2 jVBK)
abbrev jVKG:=(m 4 jV0)
abbrev jVBz:=(v 56)
abbrev jVCx:=(m (-1) jVBz)
abbrev jVNK:=(q jVGm)
abbrev jVFK:=(q jVAR)
abbrev jVif:=(l (o jVNK jVFK))
abbrev jVIx:=(a jV2 jVAO)
abbrev jVay:=(o jVDX (q jVIx))
abbrev jVUY:=(o jVM6 jVFD)
abbrev jVO1:=(a (k 1) jV5)
abbrev jVJb:=(a (k 1) jVAK)
abbrev jVLE:=(a jV2 jVAU)
abbrev jVEK:=(l (q jVAB))
abbrev jVUZ:=(a jVAM jVz)
abbrev jVaz:=(l (q (a jVB jVAo)))
abbrev jVa0:=(l (q (a jVGa jVAz)))
abbrev jVIB:=(m (-8) jVZ)
abbrev jVRE:=(l (q (a jVDL jVIB)))
abbrev jVKH:=(m (-16) jVh)
abbrev jVa1:=(l (q (a jVDL jVKH)))
abbrev jVBa:=(v 55)
abbrev jVBx:=(m (-1) jVBa)
abbrev jVMI:=(q jVBH)
abbrev jVsH:=(q (a jVDL (m (-32) jVf)))
abbrev jVGL:=(m (-4) jVV)
abbrev jVCB:=(v 49)
abbrev jVHA:=(m (-2) jVAw)
abbrev jVig:=(a (a jVB jVa) jVHA)
abbrev jVC8:=(v 54)
abbrev jVE0:=(m (-1) jVC8)
abbrev jVHa:=(m 2 jVAw)
abbrev jVsI:=(a (a (a jVD jVy) jVHa) jVC8)
abbrev jVa2:=(a jVBw jVBL)
abbrev jVUa:=(a jVC7 jVAw)
abbrev jVLF:=(m 2 jVBw)
abbrev jVa3:=(a jV5 jVAQ)
abbrev jVUb:=(l (q jVC8))
abbrev jVih:=(q (a (k 1) jVE0))
abbrev jVUc:=(l (q jVBz))
abbrev jVsJ:=(q (a (a jVAw jVAD) jVj))
abbrev jVsK:=(q (a (a jVBL jVAH) (v 0)))
abbrev jVsL:=(q (a (a (a jVBw jV4) jVD) jVAl))
abbrev jVii:=(a (a (a jVBL jVz) jVB) (v 4))
abbrev jVsM:=(q (a (a jVii jVX) (v 3)))
abbrev jVBb:=(v 50)
abbrev jVCC:=(m (-1) jVBb)
abbrev jVa4:=(a (k 1) jVBb)
abbrev jVBW:=(v 51)
abbrev jVB4:=(m (-1) jVBW)
abbrev jVa5:=(l (q (a (v 0) jVAW)))
abbrev jVa6:=(l (q (a jVj jVAO)))
abbrev jVUd:=(l (q jVBW))
abbrev jVsN:=(q (a (a jVTi jVB) jVAr))
abbrev jVRF:=(l (q jVBa))
abbrev jVsO:=(q (a (a (a (a (a jVAE jVBL) jVBn) jV3) jVAG) jVBk))
abbrev jVsP:=(q (a (a (a (a (a jVAJ jVAw) jVBd) jV5) jVAA) jVBq))
abbrev jVsQ:=(q (a (a (a (a (a (v 6) jVBL) jVBn) jVE) jVB) jVAu))
abbrev jVsR:=(q (a (a (a (a (a jVQ jVAw) jVBd) (v 5)) jVD) jVAl))
abbrev jVsS:=(q (a (a (a (a (a (v 9) jVBL) jVz) jVBx) jVB) (v 4)))
abbrev jVsT:=(q (a (a (a (a (a jVC jVAw) jVu) jVBa) jVD) jVY))
abbrev jVO2:=(l (o (q (a (v 8) jVF)) (q (v 8))))
abbrev jVRG:=(o (q jVF) (q jVA))
abbrev jVUe:=(o (q (a (v 9) jVQ)) (q (a (v 9) jVA)))
abbrev jVRH:=(m (-2) jVBW)
abbrev jVsU:=(a (a (a (m 6 jVt) jVHy) jVRH) jVOw)
abbrev jVa7:=(l (q (a jVDQ jVH5)))
abbrev jVRI:=(m 16 jVh)
abbrev jVij:=(q (a jVw jVBO))
abbrev jVBG:=(v 53)
abbrev jVLG:=(m (-3) jV3)
abbrev jVRJ:=(m (-6) jVBW)
abbrev jVik:=(a (a (m 7 jVt) jVLG) jVRJ)
abbrev jVFL:=(m 2 jVBG)
abbrev jVsV:=(a (a (m 12 jVt) jVHy) (m (-10) jVBW))
abbrev jVsW:=(a (a (a (m 5 jVt) jVFC) (m (-4) jVBW)) jVAw)
abbrev jVMJ:=(m 8 jVT)
abbrev jVNL:=(m 4 jVBG)
abbrev jVa8:=(m (-8) jV3)
abbrev jVRK:=(m 16 jVT)
abbrev jVJc:=(a (v 1) jVJ)
abbrev jVJd:=(m (-2) jVBz)
abbrev jVsX:=(q (a (a jVJc jVBn) jVJd))
abbrev jVIy:=(m (-2) jVBa)
abbrev jVsY:=(q (a (a jVJc jVCI) jVIy))
abbrev jVHb:=(m 2 jVBz)
abbrev jVIC:=(m 2 jVBa)
abbrev jVsZ:=(a (a (a jVBz (v 4)) jVw) jVE)
abbrev jVHB:=(m 4 jVV)
abbrev jVa9:=(m (-4) jVBz)
abbrev jVJe:=(m (-4) jVd)
abbrev jVsa:=(o (q (a (a (a jV2 jVAw) jVAD) jVa9)) (q (a (a jVAw jVAD) jVJe)))
abbrev jVDC:=(m (-1) jVCB)
abbrev jVbA:=(a (a jVA8 (v 1)) jVJ)
abbrev jVUf:=(m 2 jVCB)
abbrev jVHC:=(a jV2 jVV)
abbrev jVO3:=(q jVHC)
abbrev jVbB:=(o jVCv jVO3)
abbrev jVB6:=(m (-1) jVBG)
abbrev jVUg:=(a jV2 jVBT)
abbrev jVGo:=(a jV2 jV4)
abbrev jVKI:=(m (-8) jVv)
abbrev jVID:=(m 8 jVv)
abbrev jVbC:=(a jVBE (v 4))
abbrev jVbD:=(m (-7) jVZ)
abbrev jVUh:=(m 7 jVZ)
abbrev jVUi:=(a jVv jVp)
abbrev jVRL:=(o jVH2 jVDb)
abbrev jVbE:=(o (q (a (k 5) jVl)) (q (a jVBm jVS)))
abbrev jVRM:=(q (a jVz jVU))
abbrev jVsb:=(o (q (a (k 5) jVR)) (q (a jVBm jVU)))
abbrev jVUj:=(o (q jVOt) (q jVOr))
abbrev jVO4:=(a (k 2) jVs)
abbrev jVMK:=(a jVAa jVV)
abbrev jVsc:=(o (q (a jVEF jVk)) (q (a jVE8 jVL)))
abbrev jVbF:=(a jV0 jVN)
abbrev jVil:=(q (a jVAK jVAW))
abbrev jVim:=(q (a jVAU jVAO))
abbrev jVin:=(q (a jVGS jVAf))
abbrev jVHc:=(a (k 1) jVt)
abbrev jVEa:=(m (-16) jVc)
abbrev jVio:=(q (a jVD5 jVA0))
abbrev jVsd:=(q (a jVDL (m (-32) jVS)))
abbrev jVse:=(l (q (a jVar (m 64 jVW))))
abbrev jVEb:=(m (-4) jVO)
abbrev jVFM:=(m (-2) jVAB)
abbrev jVRN:=(a jVBH jVAB)
abbrev jVUk:=(a (k 1) jVBQ)
abbrev jVBh:=(l (q jVOl))
abbrev jVLH:=(l (q jVA5))
abbrev jVUl:=(a jVAm jVAK)
abbrev jVip:=(q (a (v 0) jVw))
abbrev jVsf:=(q (a (a jVJ jVFC) (v 1)))
abbrev jVML:=(m (-4) jVAB)
abbrev jVJf:=(m 16 jVc)
abbrev jVUm:=(a (v 7) jVAq)
abbrev jVRO:=(m (-6) jVAZ)
abbrev jVO5:=(m 3 jVAB)
abbrev jVFx:=(m 8 jVM)
abbrev jVUn:=(m 4 jVAY)
abbrev jVUo:=(m 5 jVAB)
abbrev jVsg:=(l (q (a jVDQ (m 32 jVS))))
abbrev jVsh:=(q (a (m (-64) jVW) (v 2)))
abbrev jVEn:=(m 4 jVO)
abbrev jVsi:=(q (a (a jVAM jVBK) jVY))
abbrev jVNM:=(a jV2 jVAS)
abbrev jViq:=(q (a (a jVAO jVz) jVD))
abbrev jVir:=(l (o (q (a jVJN jVL)) (q (a jVa jVk))))
abbrev jVJg:=(l (o jVDa jVMH))
abbrev jVis:=(q (a jVIr jVBX))
abbrev jVsj:=(o (q (a jVQ7 jVA6)) jVis)
abbrev jVbG:=(a jVAa jVAC)
abbrev jVbH:=(a jVAc jVAC)
abbrev jVUp:=(a (k 3) jVAR)
abbrev jVbI:=(a (k 2) jVAR)
abbrev jVsk:=(o (q (a (a (k 3) jVAW) (v 9))) (q jVYU))
abbrev jVbJ:=(o jVKm jVC5)
abbrev jVNN:=(a jV2 jVw)
abbrev jVit:=(q (a jVHt jVAP))
abbrev jVRP:=(a jVa jVb)
abbrev jVRQ:=(a jVa jVR)
abbrev jVRR:=(l (q (a (v 9) jVAf)))
abbrev jVNO:=(l (q (a jVEj jVAT)))
abbrev jVbK:=(l (q (a jVDL jVKz)))
abbrev jVE1:=(m (-4) jVS)
abbrev jVDD:=(l (q (v 9)))
abbrev jVRS:=(a (v 9) jVf)
abbrev jVUq:=(a jVA1 jVAB)
abbrev jVMM:=(a (k 2) jVAD)
abbrev jViu:=(a (a jVAB jVAA) jVj)
abbrev jViv:=(q (a (a jVAS jVAG) (v 0)))
abbrev jVUr:=(a jV2 jVAZ)
abbrev jVO6:=(a (k 3) (v 5))
abbrev jViw:=(q (a (a jVm (v 9)) jVAr))
abbrev jVIE:=(l (q (a jVD (v 1))))
abbrev jVGp:=(l (q (a (v 1) jVB)))
abbrev jVsl:=(q (a (a jVD jVCE) (v 1)))
abbrev jVFN:=(m 11 jVB)
abbrev jVbL:=(l (q (a jVDQ jVIp)))
abbrev jVIz:=(m (-3) jVV)
abbrev jVJh:=(m (-10) jVB)
abbrev jVRT:=(m 34 jVL)
abbrev jVRU:=(m 5 jVv)
abbrev jVHd:=(m 3 jVB)
abbrev jVLI:=(m 16 jVL)
abbrev jVE2:=(m 4 jVS)
abbrev jVUs:=(a (a (k 7) jVY) (v 5))
abbrev jVbM:=(o (q jVUL) (q jVTq))
abbrev jVbN:=(a jVAC jVAp)
abbrev jVUt:=(a jVAa jVAK)
abbrev jVbO:=(a (k 3) jVAU)
abbrev jVIF:=(m 4 jVd)
abbrev jVUu:=(a (k 2) jVAU)
abbrev jVbP:=(a jVAa jVAB)
abbrev jVix:=(q (a jVAB jVAU))
abbrev jVbQ:=(a (k 3) jVAS)
abbrev jVbR:=(a jVAS jVAK)
abbrev jVIG:=(a jV2 jVf)
abbrev jVO7:=(q jVIG)
abbrev jViy:=(l (o jVO7 jVEz))
abbrev jViz:=(q (a jVv jVEb))
abbrev jVFO:=(m 2 jVAQ)
abbrev jVbS:=(a jVAY jVAm)
abbrev jVbT:=(a jVAp jVAQ)
abbrev jVRV:=(a (k 2) jVz)
abbrev jVi0:=(q (a (k 1) jVBT))
abbrev jVMN:=(a (k 1) jVAZ)
abbrev jVsm:=(o jVMI (q (a jVBH jVAM)))
abbrev jVi1:=(q (a jVj jVt))
abbrev jVLJ:=(l (q jVAb))
abbrev jVi2:=(q (a jVK4 jVX))
abbrev jVO8:=(q jVBj)
abbrev jVsn:=(a (a jVEV (m 6 jVX)) jVF9)
abbrev jVGq:=(m (-2) jVAb)
abbrev jVJi:=(m (-3) jVu)
abbrev jVso:=(a (a jVEW (m 7 jVX)) jVJi)
abbrev jVRW:=(m (-6) jVAb)
abbrev jVsp:=(a (a (k 41) (m 12 jVX)) jVF9)
abbrev jVsq:=(a (a (k 122) (m 38 jVX)) (m (-21) jVu))
abbrev jVUv:=(m 5 jVX)
abbrev jVO9:=(m (-4) jVAb)
abbrev jVbU:=(m (-8) jVu)
abbrev jVi3:=(q (a jV9 jVEn))
abbrev jVUw:=(a (k 3) jVg)
abbrev jVsr:=(o (q jVUw) (q (a jVBE jVT)))
abbrev jVEA:=(m (-4) (v 5))
abbrev jVI0:=(a (k 1) jVS)
abbrev jVPA:=(l (q (a jVI0 jVAA)))
abbrev jVI1:=(l (q (a jVl jVAG)))
abbrev jVbV:=(o jVDB (q (a (a (a jVx jVX) jVD) jVA)))
abbrev jVss:=(b 1 jVPA (b 2 jVI1 (l jVbV)))
abbrev jVUx:=(l (q (a jVGd jVAD)))
abbrev jVi4:=(a (a jVO jVA7) jVA)
abbrev jVst:=(q (a (a (a jVb jVBO) (v 8)) jVn))
abbrev jVRX:=(q (a jVR jVO))
abbrev jVUy:=(o (q (a jVR (v 8))) jVRX)
abbrev jVUz:=(l (q (a (a jVT jVy) jVAP)))
abbrev jVU0:=(l (q (a jVEQ (m (-64) jVL))))
abbrev jVU1:=(l (q (a jVUw jVEC)))
abbrev jVRY:=(l (q (a jVEe jVAX)))
abbrev jVU2:=(a jVA jVn)
abbrev jVU3:=(l (q (a (a jVU2 jVBS) jVu)))
abbrev jVNP:=(a jVm jVf)
abbrev jVU4:=(l (q (a jVNP jVAj)))
abbrev jVRZ:=(l (q (a jVl jVBt)))
abbrev jVPB:=(l (q (a jVAA jVh)))
abbrev jVKJ:=(l (q jVFd))
abbrev jVPC:=(l (q (a (a jVf jVAF) jVj)))
abbrev jVPD:=(l (q (a (a jVp jV6) (v 0))))
abbrev jVRa:=(l (q (a jVGT jVAz)))
abbrev jVU5:=(l (q (a (a (a (a (a jVp jVr) (v 8)) (v 2)) jVG) (v 1))))
abbrev jVPE:=(q (a jV9 jVU))
abbrev jVRb:=(l (q (a jVGe jVBA)))
abbrev jVbW:=(a jVl (v 8))
abbrev jVsu:=(l (o jVDb (q (a jVbW jVBR))))
abbrev jVi5:=(l (q (a (a (a jVA8 jVi) jVAE) jVBB)))
abbrev jVbX:=(l (q (a (a (a (a (a (v 4) jVp) jVAn) jVP) (v 8)) jV7)))
abbrev jVU6:=(l (q (a (a (a (a (a jVY jVf) jVAj) (v 3)) jVA) jV8)))
abbrev jVU7:=(l (q (a (a (a (a (a (v 7) jVp) jVr) jVw) (v 8)) (v 2))))
abbrev jVU8:=(o jVCk (q jVa))
abbrev jVU9:=(o jVCk jVEz)
abbrev jVVA:=(l (q (a (a jVg jVa) jVAL)))
abbrev jVVB:=(l (q (a jVE5 (m 64 jVL))))
abbrev jVVC:=(l (q (a jVFk jVV)))
abbrev jVPF:=(m (-6) jVV)
abbrev jVi6:=(a (a (a (a (a jV2 jVAF) jVDj) jVH) jVP) jVPF)
abbrev jVPG:=(q (v 2))
abbrev jVPH:=(l (o (q jVE9) jVPG))
abbrev jVi7:=(o (q (a jVLc jVAi)) (q (a jVGz jVAg)))
abbrev jVbY:=(o (q jVL) (q jVFo))
abbrev jVsv:=(o (q (a jVDx jVE2)) jVst)
abbrev jVi8:=(l (o jVDb (q (a (a jVIr (v 8)) jVBR))))
abbrev jVi9:=(o (q jVY) (q jVIq))
abbrev jVbZ:=(a jVAa jVT)
abbrev jVba:=(o (q (a (a (k 2) jVg) jVEC)) (q (a jVbZ jVFk)))
abbrev jVsw:=(a (a (a jVMz jVi) jVAE) jVBB)
abbrev jVjA:=(l (o (q (a jVGc jVC)) (q (a jVc (v 9)))))
abbrev jVI2:=(m (-16) jVL)
abbrev jVLK:=(m 3 jVV)
abbrev jVsx:=(q (a (a jVTW jVAi) jVN))
abbrev jVsy:=(q (a (a jVFt jVAg) jVI))
abbrev jVsz:=(o (q (a jVM3 jVE2)) (q (a (a (a jVMv jVBO) (v 8)) jVn)))
abbrev jVjB:=(q (a jVKB jVA))
abbrev jVMO:=(l (q (a jVU jVb)))
abbrev jVbb:=(o (q (a jVJy (v 8))) jVRX)
abbrev jVGr:=(a (k 1) jVZ)
abbrev jVs0:=(b 34 (b 33 jVsu jVCz) (b 35 jVi5 jVbX))
abbrev jVs1:=(q (a (a (a (a (a jVAa jVAF) jVDj) jVH) jVP) jVPF))
abbrev jVs2:=(o (q (a jVHM jVG)) (q (a jVW jVJ)))
abbrev jVRc:=(a (k 2) jVS)
abbrev jVRd:=(a jVAa jVl)
abbrev jVbc:=(a jVH8 jVD)
abbrev jVbd:=(a jVl jVB)
abbrev jVbe:=(l (q (a jVp jVAH)))
abbrev jVjC:=(q (a jVa jVC))
abbrev jVjD:=(q (a jVa jVw))
abbrev jVs3:=(o (q (a jVy (v 9))) (q (a jVy jVd)))
abbrev jVjE:=(q (a (v 9) jVAP))
abbrev jVPI:=(a jVGJ jVE)
abbrev jVjF:=(q (a jVPI jVAg))
abbrev jVs4:=(q (a (a jVIv jVAQ) jVAj))
abbrev jVs5:=(q (a jVDc (m (-64) jVT)))
abbrev jVs6:=(q (a (a (a (v 9) jVW) jVDR) jVAd))
abbrev jVRe:=(a jVC jVx)
abbrev jVs7:=(q (a (a jVRe jVC0) jVAM))
abbrev jVbf:=(a jVAK jV4)
abbrev jVbg:=(l (q (a jVbf jVAs)))
abbrev jVbh:=(l (q (a (a jVAU jV0) jVAt)))
abbrev jVjG:=(q (a jVp jVDw))
abbrev jVMP:=(l (q (a jVAD jVO)))
abbrev jVjH:=(q (a (a jV0 jVAA) jVj))
abbrev jVjI:=(q (a (a jV4 jVAG) (v 0)))
abbrev jVJj:=(a jVH jVB)
abbrev jVRf:=(l (q (a jVJj jVBO)))
abbrev jVbi:=(a jVAK jVp)
abbrev jVbj:=(a jV4 jVi)
abbrev jVs8:=(a (a (a jVbj (v 9)) (v 3)) jVZ)
abbrev jVHD:=(a (k 1) jVAC)
abbrev jVLL:=(m (-4) jVAO)
abbrev jVjJ:=(q (a (v 4) jVO))
abbrev jVVD:=(o jVDW (q (a (a jVp (v 9)) jV7)))
abbrev jVVE:=(l (q (a (a (a jVAx jVb) jV6) jVBA)))
abbrev jVVF:=(l (q (a (a (a jVAy jVO) jVAF) jVBC)))
abbrev jVs9:=(q (a (a (a (a (a jVAk jV4) jVAs) jVU) jV6) jVBA))
abbrev jVtA:=(q (a (a (a (a (a jVAh jV0) jVAt) jVR) jVAF) jVBC))
abbrev jVtB:=(q (a (a (a (a (a (v 8) jV4) jVi) jVAm) (v 9)) (v 3)))
abbrev jVJk:=(l (o jVhE (q (v 6))))
abbrev jVI3:=(l (o (q (a (v 7) jVQ)) (q (v 7))))
abbrev jVtC:=(q (a (a jVD jVB8) (v 1)))
abbrev jVPJ:=(m 6 jVO)
abbrev jVEL:=(m (-4) jVU)
abbrev jVEo:=(m (-2) jVAO)
abbrev jVMQ:=(a (v 6) (v 5))
abbrev jVtD:=(q (a (a jVMQ jVAi) jVAB))
abbrev jVtE:=(a (a (a (v 6) jVAe) (v 7)) jVAB)
abbrev jVKK:=(a jVA (v 7))
abbrev jVtF:=(a (a (a (a jVKK jVh) jVAm) jVAn) jVAB)
abbrev jVGM:=(m (-3) jVU)
abbrev jVVG:=(a (m 7 jVO) jVGM)
abbrev jVVH:=(m (-6) jVAO)
abbrev jVVI:=(m 12 jVO)
abbrev jVVJ:=(m 38 jVO)
abbrev jVVK:=(m (-21) jVU)
abbrev jVKL:=(m (-31) (v 3))
abbrev jVIH:=(m 5 jVO)
abbrev jVNQ:=(m 3 jV0)
abbrev jVVL:=(m 21 jVO)
abbrev jVKM:=(m (-8) jVU)
abbrev jVLM:=(m (-12) (v 3))
abbrev jVtG:=(l (q (a jVD9 (m 64 jVT))))
abbrev jVMR:=(m (-7) jVB)
abbrev jVPK:=(m (-3) jV0)
abbrev jVPL:=(m (-13) (v 1))
abbrev jVD0:=(m 8 (v 3))
abbrev jVtH:=(q (a (a jVEu jVAm) jVr))
abbrev jVtI:=(q (a (a jVi jVAQ) jVc))
abbrev jVtJ:=(o (q (a jVF5 jVD)) (q (a jVh jVB)))
abbrev jVbk:=(a jVAc jVq)
abbrev jVLN:=(a jV2 (v 3))
abbrev jVHe:=(m (-3) (v 4))
abbrev jVGN:=(m 3 (v 4))
abbrev jVRg:=(a jV2 jVAK)
abbrev jVbl:=(o jVLb jVCh)
abbrev jVVM:=(a jV2 jVAP)
abbrev jVVN:=(m 3 jVAO)
abbrev jVGO:=(a (k 1) (v 9))
abbrev jVbm:=(a jVAR jVAY)
abbrev jVtK:=(a (a jVAM jVA1) (m 4 jVBV))
abbrev jVVO:=(m (-4) jVBV)
abbrev jVtL:=(q (a (a jVAd jVAZ) jVVO))
abbrev jVjK:=(l (o jVCj jVM6))
abbrev jVI4:=(a jV2 jV1)
abbrev jVRh:=(a (k 1) jVAm)
abbrev jVVP:=(l (q (a (v 9) jVAe)))
abbrev jVVQ:=(l (q (a jVEj jVAX)))
abbrev jVbn:=(l (q (a jVGJ jVA0)))
abbrev jVtM:=(a (a (a jVAm jVR) (v 9)) (v 3))
abbrev jVPM:=(q jVBK)
abbrev jVHf:=(l (o (q jVQ) (q jVF)))
abbrev jVI5:=(l (o (q (a (v 5) jVA)) (q (a (v 5) jVF))))
abbrev jVbo:=(o (q (a (v 8) jVE)) (q (a (v 8) jVF)))
abbrev jVHE:=(l (o (q (a (v 7) jVE)) (q (a (v 7) jVA))))
abbrev jVVR:=(a jVz (v 9))
abbrev jVbp:=(a jVMQ jVAo)
abbrev jVtN:=(a (a (a jVKK jVU) jVBK) jVAs)
abbrev jVII:=(a (v 1) jVD)
abbrev jVPN:=(m (-2) jVBV)
abbrev jVIJ:=(m (-2) jVA5)
abbrev jVKN:=(m 2 jVBV)
abbrev jVjL:=(l (o (q jVEu) jVCX))
abbrev jVRi:=(l (q (a jVPI jVAT)))
abbrev jVVS:=(l (q (a (v 6) jVAi)))
abbrev jVPO:=(l (q (a jVGJ jVAg)))
abbrev jVRj:=(a jVC jVl)
abbrev jVtO:=(q (a (a jVAO jV5) jVAq))
abbrev jVRk:=(a jVAW jV3)
abbrev jVDs:=(m 2 jVAO)
abbrev jVbq:=(a jVR jVDs)
abbrev jVVT:=(l (q (a (k 1) jVAS)))
abbrev jVNR:=(l (q (a jVJj jVAt)))
abbrev jVtP:=(q (a (a jVAO jVR) jVJ))
abbrev jVVU:=(a jV4 jVa)
abbrev jVPP:=(a jVAR jVt)
abbrev jVRl:=(l (q (a (v 0) jV9)))
abbrev jVMS:=(l (q (a jVj jVv)))
abbrev jVjM:=(o jVCh (q (a (a jVGW (v 9)) jV7)))
abbrev jVtQ:=(a (a (a jVBE jVAx) jVx) jV6)
abbrev jVtR:=(q (a (a jVD jVBp) (v 1)))
abbrev jVRm:=(a jVMQ jVAf)
abbrev jVVV:=(a (a (v 6) jVAi) (v 7))
abbrev jVI6:=(m (-4) jVAC)
abbrev jVHg:=(m (-3) jVO)
abbrev jVbr:=(m (-6) jVAC)
abbrev jVVW:=(m 3 jV3)
abbrev jVVX:=(m 64 jVc)
abbrev jVbs:=(a jVAa jVAO)
abbrev jVjN:=(l (o jVDJ jVNK))
abbrev jVbt:=(l (q (a jVPI jVAX)))
abbrev jVbu:=(a (v 6) jVAn)
abbrev jVVY:=(l (q jVbu))
abbrev jVbv:=(l (q (a jVGJ jVAj)))
abbrev jVVZ:=(a (k 2) jV9)
abbrev jVRn:=(a (v 2) jVD)
abbrev jVbw:=(l (q (a (v 0) jVz)))
abbrev jVjO:=(q (a jVj jVu))
abbrev jVNS:=(a (k 3) (v 4))
abbrev jVVa:=(a jVs (v 9))
abbrev jVtS:=(q (a (a (a jVAx jVp) jV6) jVBA))
abbrev jVbx:=(a jVAy jVf)
abbrev jVtT:=(q (a (a jVbx jVAF) jVBC))
abbrev jVby:=(a jVMQ jVAe)
abbrev jVtU:=(a (a (a jVKK jVW) jVBQ) jVAo)
abbrev jVMT:=(m (-3) jVv)
abbrev jVtV:=(a (a jVEW (m 7 jVf)) jVMT)
abbrev jVtW:=(a (a (k 130) (m 38 jVf)) (m (-21) jVv))
abbrev jVtX:=(a (a jVEF (m 5 jVf)) jVB8)
abbrev jVtY:=(a (a (k 20) (m 5 jVf)) jVMT)
abbrev jVtZ:=(a (a (k 70) (m 21 jVf)) jVKI)
abbrev jVbz:=(m (-14) jVL)
abbrev jVIK:=(a jVAc (v 9))
abbrev jVPQ:=(k (-64))
abbrev jVta:=(o (q (a jVC jVAT)) (q (a jVER jVAf)))
abbrev jVNT:=(l (q (a jVGl jVAP)))
abbrev jVtb:=(q (a (a jVu jVAU) jVf))
abbrev jVtc:=(q (a (a jVAa jVa) jVGF))
abbrev jVb0:=(a jVAc jVa)
abbrev jVVb:=(a (k 3) jVy)
abbrev jVb1:=(a (k 2) jVy)
abbrev jVRo:=(a (k 3) jV1)
abbrev jVjP:=(q (a jV1 jVa))
abbrev jVb2:=(a jVV jVl)
abbrev jVjQ:=(o jVFD (q jVRk))
abbrev jVjR:=(q (a jVNS jVO))
abbrev jVtd:=(a (a jVEW (m 7 jVO)) jVGM)
abbrev jVb3:=(o (q (a jVAc jVb)) (q jVFG))
abbrev jVMU:=(l (o (q jVe) (q jVQv)))
abbrev jVRp:=(o (q jVIv) (q jVL7))
abbrev jVb4:=(b 1 jVhd jVTR)
abbrev jVte:=(o jVCW (q (a jVQY jVy)))
abbrev jVtf:=(a (a (a jVv jVy) jVG) (v 9))
abbrev jVtg:=(a (a (a jV9 jVa) jVJ) jVC)
abbrev jVPR:=(l (q (a jVGe jVAe)))
abbrev jVth:=(b 11 (l (q (a jVm jVZ))) (l (q (a jVm jVh))))
abbrev jVjS:=(l (q (a jVDc (m (-16) jVT))))
abbrev jVjT:=(l (q (a jVOs jVDU)))
abbrev jVti:=(b 14 (b 13 (l (o (q (a jVX jVn)) (q (a jVX jVi)))) jVjS) (b 15 (l (q (a (a jVh jV4) jVAP))) jVjT))
abbrev jVVc:=(l (q (a (v 9) jVAi)))
abbrev jVRq:=(l (q (a jVEj jVAg)))
abbrev jVtj:=(b 22 (b 21 (l (q (a (a jVRj jVBd) jVt))) (l (q (a (a jVa jVz) jVAq)))) (b 23 (l (q (a (a jVy jVu) jVA0))) jVBy))
abbrev jVtk:=(b 29 jVBh (l (q (a (a jVz jVAG) (v 0)))))
abbrev jVVd:=(l (q (a (a (a jVAx jVx) jV6) jVBA)))
abbrev jVb5:=(a (v 8) jVz)
abbrev jVtl:=(b 36 (b 34 (b 33 (l (q (a (a (a (a (a jVz jVn) (v 9)) (v 3)) jVM) (v 2)))) jVBe) (b 35 (l (o jVCh (q (a (a jVR (v 9)) jV7)))) jVDO)) (b 38 (b 37 jVVd (l (q (a (a (a (a (a (v 5) jVz) jVAq) jVY) (v 9)) jVAr)))) (b 39 (l (q (a (a (a (a (a jVE jVu) jVA0) (v 4)) jVC) jVAV))) (l (q (a (a (a (a jVb5 jVn) jV5) (v 9)) (v 3)))))))
abbrev jVtm:=(b 42 (b 41 jVI3 jVHf) (b 43 jVI5 jVHE))
abbrev jVtn:=(b 45 (l (o jVDW (q jV0))) jVhh)
abbrev jVjU:=(q (a (a (a jVn (v 3)) jVc) (v 1)))
abbrev jVto:=(q (a (a jVD jVB3) (v 1)))
abbrev jVb6:=(l (q (a jVD9 jVRK)))
abbrev jVtp:=(q (a (a jVi jV0) jVAL))
abbrev jVjV:=(a (a (a jVGV jVAA) jVAi) jVBs)
abbrev jVLO:=(m (-3) jVd)
abbrev jVb7:=(a jVV jVr)
abbrev jVtq:=(o (q (a jVHo jVD)) (q (a jVZ jVB)))
abbrev jVb8:=(o (q (a jVg jVL)) (q (a jVG7 jVk)))
abbrev jVb9:=(a jVC jVg)
abbrev jVtr:=(q (a (a jVL7 jVAf) jVN))
abbrev jVts:=(q (a (a jVIv jVAT) jVI))
abbrev jVtt:=(o jVCW (q (a jVQY jV1)))
abbrev jVtu:=(a (a (a jVv jV1) jVG) (v 9))
abbrev jVtv:=(a (a (a jV9 jVt) jVJ) jVC)
abbrev jVVe:=(l (q (a jV9 jVAX)))
abbrev jVtw:=(q (a (a jVY0 jVJ) jVl))
abbrev jVcA:=(a jVu jVn)
abbrev jVVf:=(a jVu jVi)
abbrev jVtx:=(q (a (a jVh jVAR) jVAP))
abbrev jVty:=(q (a (a jVRj jVBu) jV3))
abbrev jVtz:=(q (a (a jVt jVw) jVAq))
abbrev jVt0:=(q (a (a jV1 jVd) jVA0))
abbrev jVKO:=(l (q jVO1))
abbrev jVt1:=(q (a (a jVw jVAG) (v 0)))
abbrev jVt2:=(o (q (a (a jVt jVR) jVJ)) (q (a (a (a jVt jVR) jVC) jVAV)))
abbrev jVt3:=(q (a (a (a (a (a jVw jVn) (v 9)) (v 3)) jVM) (v 2)))
abbrev jVcB:=(l (q (a jVj jVV)))
abbrev jVt4:=(q (a (a (a (a (a (v 5) jVw) jVAq) jVY) (v 9)) jVAr))
abbrev jVt5:=(q (a (a (a (a (a jVE jVd) jVA0) (v 4)) jVC) jVAV))
abbrev jVt6:=(a (a (a (a (v 8) jVw) jVn) jV4) (v 9))
abbrev jVjW:=(a (a jVD jVBn) (v 1))
abbrev jVt7:=(q (a (a jVi jVAC) jVAL))
abbrev jVt8:=(o (q (a jVi jVI)) (q (a jVEu jVN)))
abbrev jVjX:=(l (o (q (a jVLc jVAf)) (q (a jVGz jVAT))))
abbrev jVjY:=(b 1 jVTR jVB5)
abbrev jVcC:=(a jV2 jVAe)
abbrev jVcD:=(l (q (a jVb jVAH)))
abbrev jVcE:=(a jVR jVBI)
abbrev jVcF:=(a jVC jVi)
abbrev jVVg:=(l (q (a jVYo jVU)))
abbrev jVjZ:=(q (a jVJj jVA0))
abbrev jVt9:=(a (a (a jVAx jVl) jV6) jVBA)
abbrev jVcG:=(o jVC5 jVNK)
abbrev jVPS:=(q jVI0)
abbrev jVcH:=(l (q (a jVMM jVW)))
abbrev jVcI:=(l (q (a jVMv jVf)))
abbrev jVcJ:=(a jVX jVBH)
abbrev jVuA:=(a (a (a jV0 jVBN) jVC) jVW)
abbrev jVuB:=(a (a (a jV4 jVBS) (v 9)) jVx)
abbrev jVcK:=(l (q (a jVAC jV4)))
abbrev jVja:=(q (a jVAR jV0))
abbrev jVuC:=(o (q (a jVAR (v 9))) jVja)
abbrev jVuD:=(q (a (a jVAW jVl) jVY))
abbrev jVcL:=(m (-4) jVA5)
abbrev jVRr:=(l (q (a jVDc jVKz)))
abbrev jVjb:=(q (a jVt jVy))
abbrev jVuE:=(a (a (a jVAS jVi) (v 9)) (v 3))
abbrev jVRs:=(l (q (a jVD9 jVIp)))
abbrev jVcM:=(a jVR jVAS)
abbrev jVVh:=(m (-10) jVL)
abbrev jVVi:=(m (-4) jVAY)
abbrev jVcN:=(a jVc jVq)
abbrev jVHh:=(m 3 jVO)
abbrev jVVj:=(a (k 4) (v 9))
abbrev jVRt:=(a jVAa jVC)
abbrev jVjc:=(q (a jVAD jVS))
abbrev jVuF:=(a (a (a jV4 jVg) (v 9)) (v 3))
abbrev jVVk:=(m 6 jVS)
abbrev jVKP:=(m (-8) jVW)
abbrev jVRu:=(a (k 1) jVAG)
abbrev jVRv:=(m (-4) jVAM)
abbrev jVHi:=(l (o jVLk (q jVN)))
abbrev jVuG:=(b 1 (l (q (a jVGl jVAD))) (b 2 jVbe jVBv))
abbrev jVjd:=(l (o jVDa jVO3))
abbrev jVcO:=(l (q (a jVEw jVAP)))
abbrev jVVl:=(l (q (a (v 0) jVs)))
abbrev jVRw:=(m 3 jVAM)
abbrev jVje:=(q (a (v 6) jVAo))
abbrev jVcP:=(a (k 1) jVAW)
abbrev jVcQ:=(l (q jVCB))
abbrev jVcR:=(a jV2 jVA5)
abbrev jVuH:=(q (a (a jVLw (v 9)) jVAr))
abbrev jVuI:=(a (a (a jVBH jVx) (v 9)) (v 3))
abbrev jVVm:=(m 3 jVAb)
abbrev jVRx:=(a (k 1) jVAb)
abbrev jVNU:=(m 3 jVv)
abbrev jVcS:=(o (q jVB) (q jVEX))
abbrev jVuJ:=(a (a (a jVAd jVi) (v 9)) (v 3))
abbrev jVVn:=(a (k 3) jVf)
abbrev jVcT:=(a jVBE jVp)
abbrev jVcU:=(m (-5) jVM)
abbrev jVHF:=(m 3 (v 9))
abbrev jVcV:=(m (-3) jVAb)
abbrev jVFP:=(m (-3) (v 9))
abbrev jVcW:=(a (k 3) jVZ)
abbrev jVcX:=(a jVBE jVn)
abbrev jVcY:=(a jVW jVA7)
abbrev jVVo:=(a jVx jVBO)
abbrev jVcZ:=(l (q (a jVFG jVAf)))
abbrev jVLP:=(m (-8) jVM)
abbrev jVjf:=(q (a jVDc jVLP))
abbrev jVjg:=(q (a jVFt jVAH))
abbrev jVNV:=(l (q (a jVi jVW)))
abbrev jVca:=(a jV9 jV6)
abbrev jVRy:=(l (q (a (a (v 2) jVC) jVAo)))
abbrev jVRz:=(l (q (a jVaa jVAz)))
abbrev jVuK:=(o jVDb (q (a jVbW jV7)))
abbrev jVjh:=(a (a (a jVr (v 3)) jVK) (v 1))
abbrev jVji:=(q (a jVD9 jVFx))
abbrev jVjj:=(q (a jVAD jVV))
abbrev jVjk:=(a (a (a jVEu jVAF) jVAP) jVBs)
abbrev jVVp:=(o (q (a jVA jVAL)) (q (a jVCy jVAP)))
abbrev jVjl:=(l (o (q (a jVg jVAH)) (q (a jVG7 jVAD))))
abbrev jVHG:=(l (o (q jVP) (q jVLN)))
abbrev jVcb:=(o (q jVTc) (q jVTd))
abbrev jVPT:=(l (o (q (a (k 3) jVH)) (q (a jVBE (v 2)))))
abbrev jVNW:=(a (k 1) jVc)
abbrev jVcc:=(o (q (a jVAc jVr)) (q jVNW))
abbrev jVcd:=(a jVAa jVr)
abbrev jVce:=(a (k 2) jVc)
abbrev jVVq:=(o (q (a (k 2) jVC)) (q (a jVAa (v 9))))
abbrev jVcf:=(a (v 1) (v 9))
abbrev jVIL:=(l (o (q jVH) (q jVHN)))
abbrev jVVr:=(o (q jVQd) (q jVZh))
abbrev jVuL:=(o (q (a jVBm jVe)) (q (a (k 5) (v 1))))
abbrev jVuM:=(l (o jVDB (q (a jVVo jVw))))
abbrev jVuN:=(b 2 (b 1 jVCU (l (q (a jVcY jVd)))) (b 3 jVuM (b 4 jVPA jVI1)))
abbrev jVuO:=(a (a (a jVO jVw) jVB) (v 8))
abbrev jVjm:=(o jVDJ (q (a (a (a jVb jVd) jVD) jVA)))
abbrev jVcg:=(o jVDb jVKq)
abbrev jVch:=(o jVJ4 jVCW)
abbrev jVuP:=(q (a (a jVZK jVB) jVZ))
abbrev jVuQ:=(q (a (a jVZL jVD) jVn))
abbrev jVuR:=(o (q jVb7) (q (a jVV jVg)))
abbrev jVuS:=(q (a (a (a (v 8) jVZ) jVB3) jVy))
abbrev jVuT:=(q (a (a jVU2 jVBt) jVa))
abbrev jVjn:=(q (a jVl jVBu))
abbrev jVPU:=(a (k 1) jVy)
abbrev jVLQ:=(l (q jVPU))
abbrev jVuU:=(o (q (a (a jVd jVl) jVD)) (q (a (a (a jVd jVl) jVA) jVAV)))
abbrev jVuV:=(q (a (a (a (a (a jVm jVr) (v 8)) (v 3)) jVL) (v 2)))
abbrev jVVs:=(l (q (a (v 0) jVp)))
abbrev jVci:=(l (q (a jVj jVf)))
abbrev jVcj:=(o jVDb (q (a (a jVIr (v 8)) jV7)))
abbrev jVuW:=(a (a (a (a jVAx jVm) jVAn) jVh) jVAE)
abbrev jVuX:=(a (a (a (a jVAy jVX) jVAj) jVi) jVAJ)
abbrev jVuY:=(q (a (a (a (a (a (v 5) jVm) jVAn) jVY) (v 8)) jVAr))
abbrev jVuZ:=(q (a (a (a (a (a jVE jVX) jVAj) (v 4)) jVA) jVAV))
abbrev jVua:=(a (a (a jVZU jVr) jV1) (v 8))
abbrev jVub:=(q (a (a jVC jVBp) (v 1)))
abbrev jVjo:=(q (a jVAD jVu))
abbrev jVuc:=(o (q (a jVAc jVs)) (q jVFr))
abbrev jVck:=(o (q (a jVAa jVe)) (q (a (k 2) (v 1))))
abbrev jVud:=(o (q (a jVBE jVr)) (q (a (k 3) jVc)))
abbrev jVue:=(o (q (a (k 5) jVD)) (q (a jVBm jVB)))
abbrev jVuf:=(o (q (a jVGU jVAG)) (q (a jVS jVAA)))
abbrev jVcl:=(a (v 9) jVc)
abbrev jVcm:=(a (k 4) jVD)
abbrev jVcn:=(a jVBU jVB)
abbrev jVug:=(o jVDa (q (a (a jVl jVAt) jV9)))
abbrev jVR0:=(l (q (a jVId jVAA)))
abbrev jVVt:=(l (q (a jVi jVAG)))
abbrev jVuh:=(a (a (a jVW jV9) jVB) (v 8))
abbrev jVui:=(a (a (a jVx jVv) jVD) jVA)
abbrev jVjp:=(q (a jVGd jVAf))
abbrev jVuj:=(o (q (a jVO jVo)) (q (a jVO jVr)))
abbrev jVIM:=(a (k 1) jVT)
abbrev jVNX:=(l (q jVIM))
abbrev jVco:=(a jVA jVg)
abbrev jVuk:=(q (a (a jVco jVBD) jVV))
abbrev jVul:=(q (a (a jVv jVR) jVAe))
abbrev jVum:=(q (a (a jV9 jVU) jVAX))
abbrev jVcp:=(l (q (a jVTp jVS)))
abbrev jVjq:=(q (a (a jVR jV6) (v 0)))
abbrev jVcq:=(l (q (a (a (v 2) jVC) jVAn)))
abbrev jVcr:=(l (q (a jVaa jVAj)))
abbrev jVun:=(q (a (a jVv jVi) jVD))
abbrev jVuo:=(a (a (a jVKr jVi) jVA) jVAV)
abbrev jVcs:=(a jVR jVo)
abbrev jVup:=(a (a (a jVcs (v 8)) (v 3)) jVL)
abbrev jVct:=(a jVi (v 8))
abbrev jVcu:=(o jVED (q (a jVct jV7)))
abbrev jVuq:=(q (a (a (a (a (a jVAx jVR) jVAe) jVZ) jVAE) jVBA))
abbrev jVur:=(q (a (a (a (a (a jVAy jVU) jVAX) jVn) jVAJ) jVBC))
abbrev jVus:=(q (a (a (a (a (a (v 5) jVR) jVAe) jVY) (v 8)) jVAr))
abbrev jVut:=(q (a (a (a (a (a jVE jVU) jVAX) (v 4)) jVA) jVAV))
abbrev jVuu:=(q (a (a (a (a (a (v 7) jVR) jVo) jVm) (v 8)) (v 3)))
abbrev jVuv:=(q (a (a jVC jVA4) (v 1)))
abbrev jVVu:=(l (q (a jVAD jVf)))
abbrev jVLR:=(m (-3) jVf)
abbrev jVuw:=(a (a (a (a (a jVBE jVZ) jVAF) jVAP) jVBs) jVLR)
abbrev jVjr:=(l (o (q (a (k 7) jVP)) (q (a jVBc (v 3)))))
abbrev jVjs:=(o (q (a jVAa jVo)) (q (a (k 2) jVM)))
abbrev jVux:=(o (q (a (k 7) jVH)) (q (a jVBc (v 2))))
abbrev jVuy:=(o (q (a jVr jVAH)) (q (a jVGg jVAD)))
abbrev jVNY:=(l (o (q jVH1) (q jVU)))
abbrev jVcv:=(o (q jVEe) (q jVIn))
abbrev jVcw:=(a jVS jVAs)
abbrev jVcx:=(a (v 8) jVT)
abbrev jVuz:=(o (q (a jVBE jVe)) (q (a (k 3) (v 1))))
abbrev jVcy:=(a jVBE jVb)
abbrev jVcz:=(a (k 3) jVO)
abbrev jVPV:=(l (q (a jVb jVAG)))
abbrev jVc0:=(o jVCj (q (a jVcE jVy)))
abbrev jVVv:=(l (q (a (a (a jVf jVy) jVB) (v 8))))
abbrev jVVw:=(o jVCW (q (a (a (a jVp jVa) jVD) jVA)))
abbrev jVjt:=(a (a (a jV9 jVBI) (v 8)) jVi)
abbrev jVju:=(q (a jVV jVA))
abbrev jVjv:=(q (a jVs jVv))
abbrev jVR1:=(o (q (a jVs (v 8))) jVjv)
abbrev jVNZ:=(l (q (a jVEQ jVIm)))
abbrev jVVx:=(l (q (a jVFu jVAg)))
abbrev jVVy:=(l (q (a (a jVG4 jVY) jVAX)))
abbrev jVVz:=(l (q (a jVG4 jVAj)))
abbrev jVV0:=(l (q (a (a jVFt jV0) jVAH)))
abbrev jVV1:=(l (q (a (a jVM9 jVBt) jV3)))
abbrev jVV2:=(l (q (a (a jVa jVm) jVAo)))
abbrev jVV3:=(a jVy jVX)
abbrev jVV4:=(l (q (a jVV3 jVAz)))
abbrev jVV5:=(l (q (a jVb jVBf)))
abbrev jVKQ:=(l (q (a jVAA jVS)))
abbrev jVPW:=(q (a jVx jVU))
abbrev jVIN:=(l (q (a jVGT jVA0)))
abbrev jVu0:=(a (a (a jVm jVg) (v 8)) (v 2))
abbrev jVV6:=(l (q (a (a jVu0 jVI) (v 1))))
abbrev jVV7:=(l (q jVaZ))
abbrev jVNa:=(l (q (a jVHQ jVBA)))
abbrev jVu1:=(a (a (a jVA8 jVl) jVAE) jVBB)
abbrev jVI7:=(l (q jVu1))
abbrev jVNb:=(l (q (a (a (a jVAv jVS) jVAJ) jVBi)))
abbrev jVV8:=(l (q (a (a (a (a (a jVAx jVm) jVAo) jVW) jVAE) jVBB)))
abbrev jVV9:=(l (q (a (a (a (a (a jVAy jVX) jVAz) jVx) jVAJ) jVBi)))
abbrev jVNc:=(l (q (a (a (a (a (a (v 4) jVm) jVAo) jVP) (v 8)) jV7)))
abbrev jVNd:=(l (q (a (a (a (a (a jVY jVX) jVAz) (v 3)) jVA) jV8)))
abbrev jVWA:=(l (q (a (a (a (a jVZU jVg) jV4) (v 8)) (v 2))))
abbrev jVNe:=(l (q (a jVE5 jVEk)))
abbrev jVWB:=(l (q (a jVAi jVd)))
abbrev jVPX:=(a (v 5) (v 4))
abbrev jVWC:=(l (q (a (a jVPX jVAe) jVt)))
abbrev jVc1:=(a (a jVF (v 6)) jVT)
abbrev jVWD:=(o (q (a (a (a (v 5) jVAn) (v 6)) jVt)) (q (a (a (a jVc1 jV4) jVAD) jVt)))
abbrev jVjw:=(q (a (a (a (a jVGU jVW) (v 2)) jV1) jVCI))
abbrev jVc2:=(q (a jVf jVN))
abbrev jVc3:=(o (q (a jVFl jVI)) jVc2)
abbrev jVu2:=(o (q (a jVHV jVb)) (q (a (v 3) jVO)))
abbrev jVc4:=(a jVf jVD)
abbrev jVc5:=(b 1 jVPV jVBy)
abbrev jVu3:=(b 2 jVc5 (b 3 (l jVc0) jVB5))
abbrev jVc6:=(l (q (a jVGe jVEb)))
abbrev jVc7:=(o (q (a jVG6 jVEn)) (q jVjt))
abbrev jVR2:=(l (q (a jVV jV9)))
abbrev jVc8:=(l (q (a (v 5) jVAn)))
abbrev jVc9:=(a jV2 jVA4)
abbrev jVjx:=(a (a (a jVv jVA4) jVA) jVh)
abbrev jVWE:=(a jVAc (v 5))
abbrev jVdA:=(a jVU jVA4)
abbrev jVdB:=(a jVAa jVv)
abbrev jVu4:=(a (a (a jVAc jVv) jVA4) jVA)
abbrev jVWF:=(a (k 3) jV9)
abbrev jVu5:=(o (q (a jVWF jVEn)) (q (a (a (a jVVZ jVBI) (v 8)) jVi)))
abbrev jVu6:=(o (q (a jVMD (v 8))) jVjv)
abbrev jVPY:=(l (q (a jVIl jVS)))
abbrev jVu7:=(q (a (a (a (a (a jVBE jVl) jVW) (v 2)) jV1) jVCI))
abbrev jVdC:=(o (q (v 9)) (q jVDq))
abbrev jVWG:=(a jVa jVD)
abbrev jVdD:=(a jVAa (v 5))
abbrev jVR3:=(a (k 2) jVE)
abbrev jVu8:=(o (q (a (a jVFc jV1) jVc)) (q (a (a (v 5) jVt) jVr)))
abbrev jVdE:=(a jV2 jVAf)
abbrev jVWH:=(a jVAc jVA)
abbrev jVjy:=(q (a jVI0 jVAP))
abbrev jVjz:=(q (a jVW jVEv))
abbrev jVj0:=(q (a jVx jVEH))
abbrev jVMV:=(l (q (a jVO jVx)))
abbrev jVWI:=(q (a jVb jVW))
abbrev jVCY:=(l (q jVM))
abbrev jVdF:=(a jV9 jVO)
abbrev jVR4:=(a jVs jVU)
abbrev jVR5:=(m 3 (v 8))
abbrev jVI8:=(m (-4) (v 7))
abbrev jVCF:=(m (-3) (v 7))
abbrev jVu9:=(a (a (a jVCM jVAo) jVs) jVCF)
abbrev jVI9:=(m 8 jVG)
abbrev jVHH:=(m (-3) (v 8))
abbrev jVR6:=(m 10 jVG)
abbrev jVPZ:=(m 8 jVf)
abbrev jVPa:=(m (-8) jVc)
abbrev jVKR:=(m 3 jVf)
abbrev jVKS:=(m (-8) jVG)
abbrev jVj1:=(l (o (q (a (k 7) jVl)) (q (a jVBc jVS))))
abbrev jVdG:=(o (q (a (k 4) jVe)) (q (a jVBU (v 1))))
abbrev jVdH:=(a jVS jVAn)
abbrev jVdI:=(a jVl jVAj)
abbrev jVj2:=(q (a jVW jVl))
abbrev jVj3:=(q (a jVG4 jV6))
abbrev jVj4:=(q (a jVo jVT))
abbrev jVEc:=(l (q jVG))
abbrev jVPb:=(q (a jVG jVN))
abbrev jVdJ:=(l (q (a jVJ jVI)))
abbrev jVWJ:=(m 3 (v 6))
abbrev jVvA:=(a (a (a jVEC jVAe) jV9) jVEm)
abbrev jVIO:=(m 8 (v 9))
abbrev jVJA:=(m (-3) (v 6))
abbrev jVJB:=(m 10 (v 9))
abbrev jVWK:=(m 17 jVK)
abbrev jVdK:=(m (-16) jVv)
abbrev jVR7:=(m 12 (v 9))
abbrev jVGs:=(m (-4) (v 6))
abbrev jVNf:=(m (-8) (v 9))
abbrev jVj5:=(o (q jVF) (q jVFB))
abbrev jVHj:=(l (o (q jVA) (q jVCy)))
abbrev jVvB:=(o (q (a (k 8) jVi)) (q (a jVCS jVh)))
abbrev jVvC:=(q (a (a jVl jVs) jVH))
abbrev jVj6:=(q (a jVJa jVAk))
abbrev jVj7:=(q (a jVAy jVI))
abbrev jVvD:=(q (a (a jVe (v 5)) jVAG))
abbrev jVj8:=(q (a jVC jVB))
abbrev jVWL:=(m 10 (v 7))
abbrev jVj9:=(l (o jVCk (q (a jVaD jV9))))
abbrev jVvE:=(a (a (a jVn jVv) jVA) jVQ)
abbrev jVkA:=(q (a jVGr jVAA))
abbrev jVvF:=(o (q (a (a jVx jVU) jVF9)) (q (a (a jVx jVj) jVBC)))
abbrev jVkB:=(q (a jVGJ jV6))
abbrev jVE3:=(l (q (v 6)))
abbrev jVvG:=(a (a (a (v 6) jVL) jVA4) jVs)
abbrev jVvH:=(q (a (a (a jVQ jVk) jVBI) jVV))
abbrev jVvI:=(q (a (a jVv jVb) jVAD))
abbrev jVkC:=(q (a jVdF jVAH))
abbrev jVvJ:=(q (a (a jVO jVAh) jVj))
abbrev jVvK:=(q (a (a jVb jVAk) (v 0)))
abbrev jVkD:=(q (a (a jVe (v 7)) jVAL))
abbrev jVvL:=(q (a (a (a (a (a jVb jVJ) (v 6)) (v 2)) jVB) (v 1)))
abbrev jVvM:=(o jVCW (q (a jVGF jVW)))
abbrev jVJC:=(a (k 3) (v 3))
abbrev jVkE:=(q (a (a (a jVAu jVq) jVAx) jVBB))
abbrev jVvN:=(a (a (a (a jVA8 jVb) jVAD) jVM) jVAx)
abbrev jVdL:=(m (-5) jVO)
abbrev jVvO:=(o (q (a jVQ jV6)) (q (a jVFH jVAF)))
abbrev jVdM:=(a jVp jVB)
abbrev jVNg:=(l (q (a jVX jVs)))
abbrev jVR8:=(q (a jVm jVV))
abbrev jVdN:=(l (q (a jVGS jVBA)))
abbrev jVWM:=(a jV1 jVu)
abbrev jVWN:=(a jVAa jVn)
abbrev jVvP:=(a (a (a (k 9) jVEH) jVAs) jV1)
abbrev jVPc:=(m 10 jVL)
abbrev jVWO:=(m 6 jVL)
abbrev jVMW:=(m 3 jVd)
abbrev jVPd:=(m 3 (v 7))
abbrev jVWP:=(a (k 2) jVw)
abbrev jVR9:=(a jVAa jVd)
abbrev jVKT:=(m (-3) jVG)
abbrev jVWQ:=(m 3 jVI)
abbrev jVWR:=(m (-3) jVI)
abbrev jVPe:=(m (-3) jVAC)
abbrev jVWS:=(m 3 jVAC)
abbrev jVdO:=(a jV2 jVBO)
abbrev jVJl:=(m (-4) jVt)
abbrev jVJm:=(m 4 jVt)
abbrev jVdP:=(l (q (a jVDL jVCa)))
abbrev jVPf:=(a (a jVDv jVY) (v 5))
abbrev jVkF:=(q (a jVPf jVRI))
abbrev jVdQ:=(a (a jVH9 (v 4)) jVE)
abbrev jVkG:=(a (a jVKC jVY) (v 5))
abbrev jVkH:=(q (a jVA1 jVI))
abbrev jVkI:=(q (a jVAZ jVN))
abbrev jVSA:=(a jV2 jVBH)
abbrev jVJD:=(m 2 jVC8)
abbrev jVKU:=(m (-2) jVC8)
abbrev jVPg:=(m (-2) jVBZ)
abbrev jVJn:=(m 2 jVBZ)
abbrev jVSB:=(m 2 jVBW)
abbrev jVdR:=(a jVy jV3)
abbrev jVdS:=(l (q jVBG))
abbrev jVWT:=(a jVBW jV1)
abbrev jVvQ:=(a (a (a jVBg jVs) jVB) (v 4))
abbrev jVkJ:=(q (a jVCC jVA5))
abbrev jVWU:=(m (-4) jVBb)
abbrev jVPh:=(m (-2) jVBb)
abbrev jVkK:=(q (a jVDQ jVCm))
abbrev jVkL:=(q (a jVKH (v 2)))
abbrev jVPi:=(m 14 jVG)
abbrev jVNh:=(m 12 (v 1))
abbrev jVGP:=(m 6 jVG)
abbrev jVEp:=(m 8 (v 1))
abbrev jVNi:=(m (-6) (v 4))
abbrev jVvR:=(a (a (a jVV jVBa) jVm) jVE0)
abbrev jVvS:=(a (a (a jVX jVC8) jVs) jVBx)
abbrev jVkM:=(a (a (a jVBa (v 4)) jVm) jVE)
abbrev jVWV:=(m 4 jVC8)
abbrev jVdT:=(a jVs jVC8)
abbrev jVdU:=(a (a jVAu (v 1)) jVJ)
abbrev jVNj:=(m (-15) (v 1))
abbrev jVkN:=(o (q jVaH) (q (a jVBE jVS)))
abbrev jVkO:=(l (o jVCW jVO7))
abbrev jVvT:=(a (a (a jVF jVQ) jVY) (v 5))
abbrev jVvU:=(a (a (a jVFB (v 6)) (v 4)) jVE)
abbrev jVkP:=(o (q jVH6) (q jVJ6))
abbrev jVSC:=(o (q (a (k 2) jVg)) (q jVbZ))
abbrev jVkQ:=(o (q (a (k 4) jVN)) (q (a jVBU jVI)))
abbrev jVC9:=(v 57)
abbrev jVEB:=(m (-1) jVC9)
abbrev jVMX:=(q jVAp)
abbrev jVNk:=(m 4 jVAC)
abbrev jVSD:=(m (-1) (v 61))
abbrev jVdV:=(l (q (a jVJR jVAi)))
abbrev jVdW:=(a (v 7) jVA2)
abbrev jVNl:=(m (-1) (v 60))
abbrev jVPj:=(a jVAa jVD)
abbrev jVSE:=(m 2 (v 60))
abbrev jVWW:=(m (-2) (v 60))
abbrev jVdX:=(a jVB jVt)
abbrev jVMY:=(m (-2) jVBG)
abbrev jVDE:=(v 59)
abbrev jVGQ:=(m (-1) jVDE)
abbrev jVPk:=(m 2 jVC9)
abbrev jVdY:=(l (q (a jVAP jV3)))
abbrev jVdZ:=(a jVC9 jVAR)
abbrev jVvV:=(a (a (a jVB6 jVw) jVB) (v 4))
abbrev jVda:=(m (-4) jVBG)
abbrev jVCq:=(v 58)
abbrev jVvW:=(a (a (a jVRB jVd) jVNl) jVBN)
abbrev jVvX:=(a (a (a jVQ (v 8)) (v 4)) jVE)
abbrev jVvY:=(a (a (m 7 jV3) jVPK) (m (-6) jVBz))
abbrev jVJo:=(m 2 jVCq)
abbrev jVdb:=(m (-2) (v 61))
abbrev jVWX:=(m 2 (v 61))
abbrev jVkR:=(a (a (a (v 61) (v 4)) jVy) jVE)
abbrev jVdc:=(a jV4 jVB6)
abbrev jVdd:=(o (q jVG6) (q jVv))
abbrev jVWY:=(a jV2 jVAp)
abbrev jVkS:=(o (q jVHY) (q jVRA))
abbrev jVkT:=(q (a jVA5 jVBT))
abbrev jVkU:=(q (a jVBK jVBM))
abbrev jVde:=(a jV2 jVA3)
abbrev jVkV:=(q (a jVAP jVt))
abbrev jVvZ:=(o (q jVB4) (q (a jVB4 jVBV)))
abbrev jVSF:=(a jVaR jVE)
abbrev jVSG:=(a jVJa (v 5))
abbrev jVNm:=(m (-3) jVB)
abbrev jVdf:=(a jVp jVAO)
abbrev jVdg:=(a (k 3) jVw)
abbrev jVkW:=(q (a jVdg jVEn))
abbrev jVkX:=(q (a jVC (v 1)))
abbrev jVdh:=(a jVHJ jVAo)
abbrev jVdi:=(a jVHJ jVAq)
abbrev jVkY:=(q (a jVAR jVv))
abbrev jVKV:=(m (-16) jVG)
abbrev jVva:=(o (q (a (a (k 3) jVAW) (v 8))) (q jVYU))
abbrev jVkZ:=(q (a jVDL jVIm))
abbrev jVKW:=(m (-16) jVK)
abbrev jVka:=(q (a jVGW jVW))
abbrev jVkb:=(q (a jVDQ jVEk))
abbrev jVLS:=(m (-16) jVI)
abbrev jVKX:=(l (o jVMt jVJx))
abbrev jVDi:=(m 4 (v 0))
abbrev jVB7:=(m 32 (v 3))
abbrev jVPl:=(a (a (a (a (a (a jVJa jVDi) jVAE) jVPd) jVB7) jVAF) jVH)
abbrev jVkc:=(q (a (a jVPl jVAe) jVAG))
abbrev jVAN:=(m (-2) (v 0))
abbrev jVEO:=(m (-16) (v 3))
abbrev jVWZ:=(a (a (a (a (v 4) jVAN) jVA) jVAh) jVEO)
abbrev jVkd:=(q (a jVWZ jVAD))
abbrev jVAI:=(m 2 (v 0))
abbrev jVWa:=(a (a (a jVJa jVAI) (v 8)) jVAk)
abbrev jVEM:=(m 16 (v 3))
abbrev jVSH:=(l (q (a (a jVWa jVEM) jVAH)))
abbrev jVdj:=(a jVEG jVf)
abbrev jVWb:=(a (a (k 1) jVAI) (v 8))
abbrev jVke:=(q (a jVWb jVAf))
abbrev jVIP:=(a jVAN jVA)
abbrev jVkf:=(q (a jVIP jVAT))
abbrev jVSI:=(a jVAI (v 8))
abbrev jVCK:=(l (q jVSI))
abbrev jVJE:=(a jVB0 jV7)
abbrev jVPm:=(l (q (a (a (a jVJE jVU) jVAN) jVA)))
abbrev jVGt:=(l (q (a jVAx (v 1))))
abbrev jVMZ:=(a jVAy jVe)
abbrev jVSJ:=(a (a jVMZ jVB0) jV7)
abbrev jVMa:=(l (q (a jVSJ jVDf)))
abbrev jVJp:=(l (q jVGW))
abbrev jVCD:=(l jVPG)
abbrev jVCV:=(l (q jVQd))
abbrev jVFy:=(l (q (a (v 7) jVAu)))
abbrev jVvb:=(a (a (a (v 4) jVC) jVo) (v 5))
abbrev jVNn:=(l (q (a jVC jVS)))
abbrev jVPn:=(m 6 (v 4))
abbrev jVJq:=(a (a jVPn jVEA) jVBi)
abbrev jVMb:=(m 3 jVS)
abbrev jVdk:=(l (q (a (a (a jVJq jVx) (v 0)) jVMb)))
abbrev jVCt:=(m (-4) (v 0))
abbrev jVBP:=(m (-32) (v 3))
abbrev jVNo:=(a (a (a (a (a (a (v 4) jVCt) jVAJ) jVCF) jVBP) jV6) (v 2))
abbrev jVvc:=(q (a (a (a jVNo jVAX) jVAA) jVO))
abbrev jVvd:=(a (a (a (a (v 4) jVCt) jVAJ) jVI8) jVBP)
abbrev jVWc:=(a (a jVvd jVAD) (v 9))
abbrev jVLT:=(a jVC jVH)
abbrev jVDS:=(m (-8) (v 3))
abbrev jVve:=(o (q (a (a (a jVWc jVM) jVE) jVO)) (q (a (a (a (a (a (a (a jVLT jVBN) jVF) jVDS) jVE) jVM) jVAP) jVO)))
abbrev jVSK:=(a (a (m 14 (v 4)) (m (-6) (v 5))) jVH)
abbrev jVvf:=(a (a (a (a (a jVSK (m (-6) jVW)) jVVk) jVAh) jVEO) jVBI)
abbrev jVdl:=(a (a (m 76 (v 4)) (m (-42) (v 5))) jVC6)
abbrev jVdm:=(m (-31) (v 7))
abbrev jVdn:=(m (-248) (v 3))
abbrev jVWd:=(a jVO0 jVEm)
abbrev jVvg:=(a (a (a (a (a (a jVWd jVIw) jVDi) jVVk) jVAh) jVEO) jVBI)
abbrev jVKY:=(m 16 (v 4))
abbrev jVdo:=(a (a jVKY (m (-5) (v 5))) jV8)
abbrev jVWe:=(m 5 (v 0))
abbrev jVIQ:=(m 8 jVS)
abbrev jVdp:=(m (-24) (v 3))
abbrev jVGu:=(a (a jV2 jVBq) jVA8)
abbrev jVvh:=(a (a (a (a (a jVGu jVBX) (m (-6) jVS)) (v 7)) jVEM) jVA4)
abbrev jVkg:=(a (a (a jVOV jVAI) (v 8)) jVAk)
abbrev jVPo:=(a jV2 jVj)
abbrev jVvi:=(q (a (a jVPo jVA) jVL))
abbrev jVvj:=(q (a (a (v 0) (v 8)) jVk))
abbrev jVkh:=(a (a jVPl jVAi) jVAG)
abbrev jVvk:=(q (a (a jVD1 jVO) jVAL))
abbrev jVvl:=(a (a (a jVJE jVW) jVAN) jVA)
abbrev jVFf:=(l (q (a (a jVQ jVe) (v 4))))
abbrev jVdq:=(l (q jVJK))
abbrev jVdr:=(b 11 jVCD jVCV)
abbrev jVki:=(a (a jVNo jVAg) jVAA)
abbrev jVWf:=(m (-6) jVh)
abbrev jVBr:=(l (q (v 1)))
abbrev jVvm:=(a (a (a (a (a jVGu jVAt) (m (-6) jVZ)) (v 7)) jVEM) jVA7)
abbrev jVNp:=(a (a jV2 jVAI) (v 8))
abbrev jVvn:=(a (a (a (a (a jVZ jVGs) jVBs) jV6) (v 2)) jVAj)
abbrev jVFz:=(m 4 (v 6))
abbrev jVvo:=(a (a (a (a (a jVn jVFz) jVBR) jVAF) jVH) jVAn)
abbrev jVds:=(a jVl (v 6))
abbrev jVvp:=(q (a (a jVS jVQ) jVe))
abbrev jVKZ:=(m (-8) (v 6))
abbrev jVKa:=(m 8 (v 6))
abbrev jVdt:=(a jV9 jVf)
abbrev jVvq:=(q (a (a jVx (v 6)) (v 1)))
abbrev jVvr:=(q (a (a jVW jVQ) jVe))
abbrev jVkj:=(a (a jVR jV6) (v 2))
abbrev jVvs:=(a (a (a jVJE jVt) jVAN) jVA)
abbrev jVNq:=(a jVAv jVH)
abbrev jVEP:=(m 4 (v 7))
abbrev jVSL:=(a jVw jVV)
abbrev jVWg:=(a (a (a jVMZ jVAI) (v 8)) jV6)
abbrev jVkk:=(a (a (a jVY jVAI) (v 8)) jVAk)
abbrev jVkl:=(q (a jVkk jVEM))
abbrev jVvt:=(q (a (a (a (a (a (a jVC jVr) (v 5)) jVAI) (v 8)) jVAk) jVEM))
abbrev jVSM:=(a (v 9) (v 2))
abbrev jVWh:=(m 3 jVu)
abbrev jVvu:=(a (a (a (a (a (a jVLT jVFC) jVF) jVDS) jVE) jVc) jVAP)
abbrev jVHk:=(m 8 (v 4))
abbrev jVdu:=(a jVu jVC)
abbrev jVNr:=(l (q jVZ0))
abbrev jVdv:=(m (-6) jVu)
abbrev jVSN:=(a (a (a (m (-6) (v 6)) jVDP) jVB0) jV7)
abbrev jVWi:=(l (q (a (a (a (a (a jVT jVGs) jVBs) jV6) (v 2)) jVAX)))
abbrev jVNs:=(l (o jVCk (q (a (a (a (a (a jVg jVFz) jVBR) jVAF) jVH) jVAe))))
abbrev jVkm:=(a (a jVi jV6) (v 2))
abbrev jVkn:=(a (a jVh jVQ) jVe)
abbrev jVvv:=(q (a (a (a (a (a jVkj jVAX) jVQ) jVe) jVAN) jVA))
abbrev jVko:=(q (a jVEy jVAf))
abbrev jVSO:=(l (q (a jVNq jVT)))
abbrev jVGv:=(a jV6 (v 2))
abbrev jVdw:=(a (a (a jVGv jVAX) jVJA) jVBs)
abbrev jVvw:=(a (a (a (a jVLT jVo) jVAI) (v 8)) (v 7))
abbrev jVSP:=(a (a (a jVSM jVM) (v 7)) (v 5))
abbrev jVKb:=(m 10 (v 4))
abbrev jVWj:=(a (a jVKb jVEA) jVH)
abbrev jVNt:=(m 3 jVX)
abbrev jVSQ:=(a (a (a (a jV2 (m 6 (v 6))) jVBF) jVB9) jV8)
abbrev jVPp:=(l (q (a jVSQ jVDj)))
abbrev jVdx:=(o (q jVDV) (q jVD))
abbrev jVSR:=(b 1 jVA9 (l (q jVPo)))
abbrev jVWk:=(o jVED (q (a (a (a (a (a jVo jVFz) jVBR) jVAF) jVH) jVAf)))
abbrev jVdy:=(l (q (a jVNW jVAA)))
abbrev jVSS:=(a jVg jVF)
abbrev jVdz:=(l (q (a (a (a jVJE jVO) jVAN) jVA)))
abbrev jVNu:=(l (q (a jVSJ jVDU)))
abbrev jVd0:=(l (q jVH6))
abbrev jVPq:=(l (q (a jVC jVh)))
abbrev jVMc:=(l (q (a (a (a jVJq jVl) (v 0)) jVJ8)))
abbrev jVPr:=(q (a jVl jVT))
abbrev jVd1:=(a (a (a (a (a jVGu jVBO) jVWf) (v 7)) jVEM) jVA6)
abbrev jVKc:=(l jVMH)
abbrev jVvx:=(q (a (a (a (a (a jVK jVGs) jVBs) jV6) (v 2)) jVAL))
abbrev jVkp:=(l (o jVFV (q (a (a (a (a (a jVq jVFz) jVBR) jVAF) jVH) jVAP))))
abbrev jVkq:=(a (a jVPl jVAP) jVAG)
abbrev jVd2:=(a jVM jVBN)
abbrev jVd3:=(a jVT (v 7))
abbrev jVPs:=(l (q (a jVSJ jVDu)))
abbrev jVkr:=(q (a jVNq jVK))
abbrev jVks:=(a (a jVNo jVAL) jVAA)
abbrev jVWl:=(a jVE jVH)
abbrev jVd4:=(a jVWl jVC)
abbrev jVST:=(l (q (a jVSQ jVEq)))
abbrev jVPt:=(l (q (a jVAV jVL)))
abbrev jVWm:=(a jVAF jVH)
abbrev jVWn:=(a (a jV2 jV6) (v 2))
abbrev jVvy:=(q (a (a jVM jVKZ) jVCO))
abbrev jVvz:=(q (a (a jVo jVKa) jVBY))
abbrev jVkt:=(a (a (a (a (a (a jVo jVFz) jVBR) jVDi) jVAE) jVB9) jV8)
abbrev jVku:=(o (q (a (a jVr jVAI) (v 8))) (q jVOG))
abbrev jVkv:=(a (a (a jVGv jVAL) jVJA) jVBs)
abbrev jVGw:=(m 32 (v 4))
abbrev jVSU:=(m (-12) (v 5))
abbrev jVWo:=(m (-5) (v 2))
abbrev jVNv:=(m 8 jVO)
abbrev jVSV:=(a jV2 jVAr)
abbrev jVv0:=(q (a (a (a (a (a (a (a jVn jV6) (v 2)) jVAX) jVQ) jVe) jVAN) jVA))
abbrev jVd5:=(a jVx jVh)
abbrev jVkw:=(o jVDB (q jVd5))
abbrev jVPu:=(l jVLd)
abbrev jVSW:=(l (q (a jVSV jVr)))
abbrev jVPv:=(l jVED)
abbrev jVd6:=(a (a jV2 jVAN) jVA)
abbrev jVv1:=(a (a (a jVd6 jVAh) jVEO) (v 9))
abbrev jVv2:=(a (a (a jVSI jVAk) jVEM) jVC)
abbrev jVv3:=(l (q (a (a (a (a (a jVc jVGs) jVBs) jV6) (v 2)) jVAg)))
abbrev jVPw:=(l (o jVDb (q (a (a (a (a (a jVr jVFz) jVBR) jVAF) jVH) jVAi))))
abbrev jVkx:=(b 1 jVv3 jVPw)
abbrev jVd7:=(l (q (a jVFG jVAP)))
abbrev jVd8:=(l (q (a jVg jVK)))
abbrev jVv4:=(a (a (a jVI0 jVAN) jVA) jVi)
abbrev jVd9:=(a jVW jVAF)
abbrev jVGx:=(l (q (a jVSJ jVEC)))
abbrev jVeA:=(l (q (a jVNq jVc)))
abbrev jVWp:=(q (a (a (a jVGv jVAg) jVJA) jVBs))
abbrev jVv5:=(a (a (a (a (a jVGv jVAg) jVAy) jVe) jVAN) jVA)
abbrev jVky:=(a (a (a (a jVLT jVq) jVAI) (v 8)) (v 7))
abbrev jVv6:=(a (a (a (a (a jVC jVq) (v 5)) jVAI) (v 8)) jVAk)
abbrev jVeB:=(a (a (a jVSM jVK) (v 7)) (v 5))
abbrev jVWq:=(m 8 jVd)
abbrev jVJr:=(l (q (a jVSQ jVFk)))
abbrev jVLU:=(l jVKl)
abbrev jVMd:=(l (q (a jVSV jVo)))
abbrev jVv7:=(o (q (a jVDx jVI)) (q (a jVO jVN)))
abbrev jVMe:=(a (k 1) jVP)
abbrev jVkz:=(o (q jVMe) (q (a jVAc (v 3))))
abbrev jVv8:=(a (a (a jVEy jVAN) jVA) jVb)
abbrev jVv9:=(a (a (a jVH1 jVAI) (v 8)) jVO)
abbrev jVwA:=(a (a (a (k 8) jVAy) jVe) jVAI)
abbrev jVeC:=(m (-6) jVa)
abbrev jVeD:=(a jVAc jVd)
abbrev jVCQ:=(l (q jVEe))
abbrev jVwB:=(q (a (a jVK3 jVAy) jVe))
abbrev jVwC:=(q (a (a (v 7) jVAx) (v 1)))
abbrev jVeE:=(m (-6) (v 3))
abbrev jVFQ:=(l (o (q jVPo) (q (v 0))))
abbrev jVwD:=(a (a (a jVBs jVJA) jV6) (v 2))
abbrev jVwE:=(a (a (a jV2 jVBR) jVWJ) jVAF)
abbrev jVk0:=(l (q (a (a (a jVJE jVh) jVAN) jVA)))
abbrev jVeF:=(l (q jVIv))
abbrev jVwF:=(a (a (a jVLT jVA2) jVF) jVDS)
abbrev jVLV:=(m 8 jVh)
abbrev jVeG:=(a jVh jVC)
abbrev jVeH:=(l (q (a jVSN jVEC)))
abbrev jVSX:=(m 32 (v 2))
abbrev jVWr:=(l (q (a jVAI (v 6))))
abbrev jVwG:=(b 2 (b 1 (l (q (a (a (a (a (a (a (a (a jVMe jVDi) jVAx) jVFw) jVSX) jVAh) jVe) jVAA) jVAE))) jVWr) (b 3 (l (q (a (a (a (a jVEP jVBR) jVc) jVAN) jVQ))) (l (q jVHU))))
abbrev jVwH:=(b 6 (b 5 jVNr jVBo) (b 7 jVEc (b 8 jVB2 (l (o (q jVD) jVCk)))))
abbrev jVSY:=(m (-32) (v 2))
abbrev jVwI:=(b 11 (b 10 (l (o (q (a (a (a (a jVF jVD) jVY) jVE) jVe)) (q (a (a (a (a (a jVF jVY) jVE) (m (-8) (v 2))) jVe) jVg)))) jVDD) (b 12 (l (q (a (a (a (a (a (a (a (a (a (v 3) jVCt) jVAy) jVEm) jVSY) jVAk) (v 1)) jVAG) jVAJ) jVM))) (b 13 (l (q (a (a (a (a (a (a (a (a (a jVD0 jVHe) jVe) jVFk) jVAI) jVDU) jVE) (m (-8) (v 2))) jVM) (v 9)))) (l (o (q (a (a (a (a (a (v 5) jVAL) (v 4)) (v 1)) (v 7)) jVT)) (q (a (a (a (a jVA0 jVAL) jVk) (v 7)) jVT)))))))
abbrev jVwJ:=(b 15 (l (o (q (a (a (a (a (a jVWE (m 8 (v 2))) jVL) (v 4)) (v 1)) jVDm)) (q (a (a (a (a (a (m 8 (v 2)) jVL) jVF) jVD) jVAq) jVAP)))) jVE3)
abbrev jVeI:=(a (a jV2 jVBC) jVAu)
abbrev jVwK:=(a (a (a (a (a jVeI jVAg) (m (-6) jVL)) (v 5)) (m 16 (v 2))) jVAe)
abbrev jVeJ:=(l (q (a jV8 jVG)))
abbrev jVeK:=(a jVAc jVg)
abbrev jVwL:=(q (a (a jVDk jVU) jVAH))
abbrev jVk1:=(l (o jVDa jVPr))
abbrev jVk2:=(q (a (a (a jVSM jVL) (v 7)) (v 5)))
abbrev jVeL:=(l (q (a jVSN jVDU)))
abbrev jVk3:=(q (a jVSV jVq))
abbrev jVWs:=(a jVx jV6)
abbrev jVeM:=(l (q (a jVSN jVDf)))
abbrev jVeN:=(m (-2) jVBw)
abbrev jVk4:=(q (a jVAP jVv))
abbrev jVwM:=(a (a (a jVBK jVb) (v 9)) (v 3))
abbrev jVwN:=(a (a (a jVKK jVO) jVC7) jVAo)
abbrev jVKd:=(m 2 jVBb)
abbrev jVMf:=(m 6 jVB)
abbrev jVwO:=(a (a (a jVBG (v 3)) jVR) jVY)
abbrev jVwP:=(a (a (a jVB6 jVP) jVU) (v 4))
abbrev jVeO:=(a (a jVAu (v 1)) jVD)
abbrev jVWt:=(a jVX jVAP)
abbrev jVeP:=(o (q (a (k 3) jVo)) (q (a jVBE jVM)))
abbrev jVWu:=(a (k 3) jVp)
abbrev jVwQ:=(o (q (a (k 9) jVA)) (q (a jVDK (v 8))))
abbrev jVwR:=(o (q (a (k 6) jVe)) (q (a jVCN (v 1))))
abbrev jVwS:=(o (q (a jVEN jVr)) (q (a jVET jVc)))
abbrev jVeQ:=(a (k 16) jVH)
abbrev jVwT:=(o (q (a (k 61) jVs)) (q (a (k (-62)) jVV)))
abbrev jVwU:=(o (q (a (k 33) jVAW)) (q (a jVOg jVAO)))
abbrev jVeR:=(o (q jVOs) (q (a jVBE jVh)))
abbrev jVk5:=(l (o (q (a (k 9) jVo)) (q (a jVDK jVM))))
abbrev jVeS:=(o (q (a (k 5) jVr)) (q (a jVBm jVc)))
abbrev jVwV:=(o (q (a jVDv jVb)) (q (a jVFR jVO)))
abbrev jVk6:=(q (a jVFG jVAA))
abbrev jVwW:=(q (a (a jVu jVZ) (v 3)))
abbrev jVk7:=(q (a (a jVz jVn) jVP))
abbrev jVWv:=(l (q (a jVG4 jVAT)))
abbrev jVeT:=(a jVFt jVAO)
abbrev jVk8:=(a (a jVM9 jVBu) jVAC)
abbrev jVk9:=(q (a jVOZ jVAz))
abbrev jVeU:=(a jVb jVDg)
abbrev jVWw:=(l (q (a (k 1) jVAR)))
abbrev jVlA:=(a (a (a (a (a jVAx jVw) jVAo) jVW) jVAE) jVBB)
abbrev jVlB:=(a (a (a (a (a jVAy jVd) jVAz) jVx) jVAJ) jVBi)
abbrev jVlC:=(a (a (a (a jVZG jVAo) jVP) (v 8)) jV7)
abbrev jVlD:=(a (a (a (a (a jVY jVd) jVAz) (v 3)) jVA) jV8)
abbrev jVlE:=(a (a (a (a (a (v 7) jVw) jVg) jVAW) (v 8)) (v 2))
abbrev jVlF:=(o (q jVTp) (q (a jVAa jVZ)))
abbrev jVWx:=(a jVAa jV0)
abbrev jVSZ:=(o (q jVER) (q jVC))
abbrev jVWy:=(m 4 jVBz)
abbrev jVwX:=(q (a (a jVAw jVAA) jVj))
abbrev jVwY:=(q (a (a jVBL jVAG) (v 0)))
abbrev jVwZ:=(a (a (a jVBL jVp) (v 9)) (v 3))
abbrev jVSa:=(m 8 jVX)
abbrev jVSb:=(a jVAa jVJ)
abbrev jVSc:=(a (k 2) jVG)
abbrev jVlG:=(l (o (q (a (k 4) jVr)) (q (a jVBU jVc))))
abbrev jVeV:=(o (q jVeK) (q jVIM))
abbrev jVeW:=(o (q (a (k 5) jVA)) (q (a jVBm (v 8))))
abbrev jVwa:=(o (q (a (k 8) jVr)) (q (a jVCS jVc)))
abbrev jVwb:=(o (q (a (k 16) jVP)) (q (a jVFn (v 3))))
abbrev jVwc:=(o (q (a (k 13) jVr)) (q (a jVFm jVc)))
abbrev jVwd:=(o (q (a (k 25) jVk)) (q (a jVHu jVL)))
abbrev jVlH:=(l (q (a jVGr jVAJ)))
abbrev jVWz:=(l (q (a jVn jVAE)))
abbrev jVeX:=(l (q jVct))
abbrev jVwe:=(q (a (a jVi jVu) jVn))
abbrev jVeY:=(a jVh jVA)
abbrev jVwf:=(q (a (a jVh jVz) jVZ))
abbrev jVwg:=(a (a (a jVS jVz) (v 8)) (v 6))
abbrev jVwh:=(a (a (a jVl jVu) jVA) jVQ)
abbrev jVSd:=(l (q (a jVI0 jVAf)))
abbrev jVwi:=(q (a (a (a jVW jVAq) jVQ) jVc))
abbrev jVwj:=(q (a (a (a jVx jVA0) (v 6)) jVr))
abbrev jVwk:=(o (q (a jVb (v 6))) jVWI)
abbrev jVW0:=(l (q (a (a jVU jVM) (v 5))))
abbrev jVlI:=(q (a jVcs jVE))
abbrev jVwl:=(o (q (a (a jVR jV1) jVY)) jVlI)
abbrev jVwm:=(q (a (a jVf jVs) jVJm))
abbrev jVlJ:=(q (a (a jVf (v 0)) jVCg))
abbrev jVwn:=(q (a (a jVp jVj) jVEA))
abbrev jVwo:=(o (q (a (a jVp jVV) jVJl)) jVwn)
abbrev jVlK:=(q (a jVDL jVNf))
abbrev jVlL:=(q (a jVDL (m (-16) jVB)))
abbrev jVlM:=(a jVPf (m 16 jVB))
abbrev jVlN:=(q (a jVM jVDm))
abbrev jVeZ:=(l (q (a jVGJ jVAL)))
abbrev jVwp:=(q (a (a (a jVQ jVr) jVCG) jVd))
abbrev jVwq:=(q (a (a jVu jV9) jVAi))
abbrev jVea:=(a jVz jVv)
abbrev jVlO:=(a (a jVv jVAh) jVj)
abbrev jVlP:=(q (a (a (v 3) jVF) jVAe))
abbrev jVSe:=(l (q (a (a jVP (v 7)) jVAX)))
abbrev jVlQ:=(q (a jVcA jVA))
abbrev jVwr:=(q (a (a jVcA jVQ) jVAl))
abbrev jVeb:=(a jVi (v 6))
abbrev jVws:=(a (a (a jV9 jVq) (v 6)) (v 4))
abbrev jVlR:=(q (a jVFr jVCg))
abbrev jVec:=(a jVm jVU)
abbrev jVwt:=(o jVDN (q (a jVIu jVf)))
abbrev jVSf:=(o jVFV (q (a (a jVn (v 6)) jVAr)))
abbrev jVlS:=(q (a jVDQ jVIO))
abbrev jVlT:=(q (a (m (-16) jVB) (v 2)))
abbrev jVlU:=(a (a (v 1) jVF) jVAi)
abbrev jVNw:=(a (a (v 1) jVF) jVAe)
abbrev jVwu:=(o (q (a jVlU jVCe)) (q (a jVNw jVCE)))
abbrev jVlV:=(q (a jVo jVDT))
abbrev jVed:=(a jV2 jVAo)
abbrev jVwv:=(o (q (a jVIK jVAA)) (q (a jVEj jVAG)))
abbrev jVSg:=(m 8 jVB)
abbrev jVSh:=(m (-8) jVB)
abbrev jVJs:=(l (o (q jVK3) (q (v 7))))
abbrev jVee:=(l (q (a jVi jVAE)))
abbrev jVW1:=(l (q jVbW))
abbrev jVlW:=(a (a jVl jVa) jVi)
abbrev jVW2:=(q (a jVS jVA))
abbrev jVlX:=(o jVW2 (q (a (a jVS jVy) jVh)))
abbrev jVef:=(l (q (a jVFG jVGH)))
abbrev jVeg:=(l (q (a (a (a jVO jVAs) jVQ) jVT)))
abbrev jVeh:=(o (q (a jVDx jVGj)) (q (a (a (a jVb jVAt) (v 6)) jVg)))
abbrev jVlY:=(l (q (a jVU jVQ)))
abbrev jVlZ:=(o (q (a jVR (v 6))) jVRX)
abbrev jVww:=(b 13 jVlY (b 14 jVMO (l jVlZ)))
abbrev jVW3:=(l (q (a (a jVf jVc) (v 5))))
abbrev jVW4:=(a (a jVp jVr) jVE)
abbrev jVei:=(l (q (a (a jVv (v 0)) jVCg)))
abbrev jVej:=(a (a jV9 jVj) jVEA)
abbrev jVek:=(l (q (a jVDL jVSh)))
abbrev jVel:=(l (q (a jVPf (m 16 jVG))))
abbrev jVem:=(l (q (a (v 6) jVAf)))
abbrev jVW5:=(l (q (a jVGJ jVAT)))
abbrev jVen:=(a (v 6) jVT)
abbrev jVW6:=(a jVQ jVg)
abbrev jVla:=(a (a jVW6 jVBt) jVt)
abbrev jVlb:=(q (a jVV3 jVAX))
abbrev jVlc:=(q (a jVi jVBf))
abbrev jVSi:=(l (q (a jVAJ jVZ)))
abbrev jVld:=(a (a jVX jVAh) jVj)
abbrev jVle:=(a (a jVm jVAk) (v 0))
abbrev jVNx:=(l (q (a (a jVP (v 7)) jVAj)))
abbrev jVlf:=(q (a (a jVa jVi) jVA))
abbrev jVwx:=(q (a (a (a jVa jVi) jVQ) jVAl))
abbrev jVW7:=(l (q (a jVds jVAu)))
abbrev jVlg:=(q (a (a (a (a (a jVm jVo) (v 6)) (v 4)) jVK) (v 3)))
abbrev jVlh:=(q (a jVHQ jVCg))
abbrev jVeo:=(o jVDX (q (a jVw jVf)))
abbrev jVwy:=(o jVDX (q (a jVJe jVv)))
abbrev jVli:=(o (q jVeb) (q (a jVAs jVT)))
abbrev jVep:=(l (q (a jVDQ jVSg)))
abbrev jVSj:=(l (q (a jVKV (v 2))))
abbrev jVW8:=(a (a (v 1) jVF) jVAn)
abbrev jVeq:=(a jV2 jVAq)
abbrev jVwz:=(a (a (a (a (a (a jVeq jVd) jVF) jVAf) jVe) jVAv) jVH)
abbrev jVer:=(a jVFH jVk)
abbrev jVes:=(a jVQ jVL)
abbrev jVw0:=(o (q (a jVer jVm)) (q (a jVes jVX)))
abbrev jVSk:=(o (q jVG) (q jVDn))
abbrev jVSl:=(o (q (a jVJ1 jVAD)) (q (a jVGa jVAH)))
abbrev jVlj:=(b 1 (l (q (a jVId jVAJ))) (b 2 jVee jVW1))
abbrev jVet:=(a jVy jVf)
abbrev jVlk:=(l (o jVED (q (a (a jVIv (v 6)) jVAr))))
abbrev jVNy:=(a jVAc jVu)
abbrev jVPx:=(m 5 jVG)
abbrev jVPy:=(m (-5) jVG)
abbrev jVeu:=(m (-6) jVB)
abbrev jVev:=(m (-7) jVG)
abbrev jVew:=(a jV2 jVAs)
abbrev jVNz:=(m (-6) jVG)
abbrev jVw1:=(b 1 jVlH (b 2 jVWz jVeX))
abbrev jVW9:=(l (q (a (a jVi jVd) jVn)))
abbrev jVw2:=(q (a (a jVh jVw) jVZ))
abbrev jVll:=(o (q jVeY) jVw2)
abbrev jVex:=(a jVl jVd)
abbrev jVlm:=(o jVDa (q (a (a jVex jVA) jVQ)))
abbrev jVln:=(q (a jVYp jVEv))
abbrev jVey:=(l (q (a (a (a jVYk jVAq) jVQ) jVc)))
abbrev jVez:=(o (q (a (a (k 3) jVx) jVEH)) (q (a (a (a jVYo jVA0) (v 6)) jVr)))
abbrev jVe0:=(l (q (a jVKn jVQ)))
abbrev jVe1:=(o (q (a jVM3 (v 6))) jVWI)
abbrev jVw3:=(q (a (a jVU jV3) (v 4)))
abbrev jVlo:=(o (q (a (a jVR jV5) jVY)) jVlI)
abbrev jVXA:=(o jVKl jVCX)
abbrev jVe2:=(l (q jVNW))
abbrev jVlp:=(a (a (a jVQ jVr) jVBl) jVa)
abbrev jVSm:=(l (q (a (a jVd jVs) jVAi)))
abbrev jVSn:=(l (q (a jVSL jVAg)))
abbrev jVXB:=(l (q (a jVn jVBu)))
abbrev jVe3:=(l (q (a jVTK jVT)))
abbrev jVSo:=(l (q (a (a jVs jVAk) (v 0))))
abbrev jVe4:=(l (q (a (a jVIv (v 6)) jVAu)))
abbrev jVlq:=(q (a (a (a (a (a jVs jVq) (v 6)) (v 4)) jVL) (v 3)))
abbrev jVSp:=(l (q (a jVm jVO)))
abbrev jVXC:=(l (q (a jVEw jVCg)))
abbrev jVSq:=(o jVC5 jVRM)
abbrev jVlr:=(o (q (a jVlU jVFC)) (q (a jVNw jVCe)))
abbrev jVw4:=(q (a (a jVf jVm) jVLn))
abbrev jVw5:=(o (q (a (a jVp jVX) jVHy)) jVwn)
abbrev jVls:=(q (a jVX jVb))
abbrev jVe5:=(o jVC5 (q (a jVF9 jVf)))
abbrev jVw6:=(a (a (a (a (a (a jVBc jVAo) jVu) jVF) jVAP) jVe) jVAv)
abbrev jVlt:=(q (a jVGe jVAo))
abbrev jVlu:=(a (a jVz jVi) jVY)
abbrev jVw7:=(q (a (a jVw jVt) jVML))
abbrev jVw8:=(q (a (a jVw jVj) jVBq))
abbrev jVe6:=(l (q (a jVDc jVGf)))
abbrev jVe7:=(l (q (a jVh jVCs)))
abbrev jVw9:=(q (a (a jV0 jVy) jVAq))
abbrev jVXD:=(l (q jVcP))
abbrev jVxA:=(q (a (a jVa jVAA) jVj))
abbrev jVXE:=(a jV1 jVX)
abbrev jVlv:=(o jVEZ (q (a jV5 jVu)))
abbrev jVlw:=(l (o jVEZ (q (a jVHy jVd))))
abbrev jVlx:=(q (a (a (a jVAy jVW) jVAF) jVBC))
abbrev jVe8:=(l (q (a jVD9 jVFZ)))
abbrev jVe9:=(m (-6) jV3)
abbrev jVfA:=(a jVi jVCM)
abbrev jVly:=(o (q jVJN) (q jVa))
abbrev jVlz:=(l (o jVJ4 jVCk))
abbrev jVl0:=(l (o jVCj (q (a jVcE jV4))))
abbrev jVl1:=(q (a (a jV0 jVy) jVAo))
abbrev jVl2:=(q (a jVVU jVAz))
abbrev jVl3:=(q (a jVb jVC0))
abbrev jVl4:=(q (a jV5 jVX))
abbrev jVxB:=(o jVDB (q (a jVVo jVs)))
abbrev jVxC:=(a (a (a jVb jVV) jVD) jVA)
abbrev jVXF:=(l (q (a jVFG jVAi)))
abbrev jVSr:=(l (q (a (a jVG4 jVY) jVAH)))
abbrev jVSs:=(l (q (a jVG4 jVAL)))
abbrev jVl5:=(q (a jVAA jVZ))
abbrev jVPz:=(a jVPX jVAD)
abbrev jVfB:=(a (v 5) jVAP)
abbrev jVfC:=(a jVfB (v 6))
abbrev jVxD:=(o jVCW (q (a jVQY jVAR)))
abbrev jVxE:=(a (a (a jVv jVAR) jVG) (v 9))
abbrev jVxF:=(a (a (a jV9 jVAC) jVJ) jVC)
abbrev jVxG:=(a (a (a jVNB jVA2) jVC) jVS)
abbrev jVxH:=(o (q (a jVMD jVGI)) (q (a (a (a jVO4 jVBD) (v 9)) jVl)))
abbrev jVxI:=(o (q (a jVM1 (v 9))) jVR8)
abbrev jVxJ:=(q (a (a jVz jVAd) jVP))
abbrev jVxK:=(q (a (a jVd jV5) (m 4 jVAM)))
abbrev jVxL:=(o (q (a (a jVw jV3) jVRv)) jVw8)
abbrev jVxM:=(q (a (a jVFu jVAB) jVAX))
abbrev jVxN:=(q (a (a jVRj jVCL) jVAK))
abbrev jVxO:=(q (a (a jVAC jV1) jVAq))
abbrev jVl6:=(q (a jVR jVDZ))
abbrev jVXG:=(l (q (a (k 1) jVAU)))
abbrev jVxP:=(q (a (a jVt jVAA) jVj))
abbrev jVxQ:=(q (a (a (a (a (a jV1 jVn) (v 9)) (v 3)) jVT) (v 2)))
abbrev jVl7:=(q (a jV4 jVu))
abbrev jVxR:=(o jVDd (q (a jVGn jVd)))
abbrev jVxS:=(q (a (a (a (a (a jVAk jV1) jVAq) jVO) jV6) jVBA))
abbrev jVxT:=(q (a (a (a (a (a jVAh jVt) jVA0) jVb) jVAF) jVBC))
abbrev jVxU:=(q (a (a (a (a (a (v 5) jV1) jVAq) jVY) (v 9)) jVAr))
abbrev jVxV:=(q (a (a (a (a (a jVE jVt) jVA0) (v 4)) jVC) jVAV))
abbrev jVxW:=(a (a (a (a (v 8) jV1) jVn) jVAS) (v 9))
abbrev jVxX:=(o (q (a jVVV jVAO)) (q (a (a (a (a jVKK jVZ) jVAS) jVAe) jVAO)))
abbrev jVxY:=(q (a (a (a (a (a (a (a (a jVEW (m 7 jVW)) jVHg) (m (-6) jV0)) jVD) jVCL) jVBF) jVAV) jVDs))
abbrev jVxZ:=(a (a (a jVA0 jVF4) jVe) jVB)
abbrev jVxa:=(a (a (a jVZ jVAM) jVi) jVAS)
abbrev jVxb:=(q (a (a (a (a (a jVCN jVA6) jVO) jV0) (v 3)) jVAW))
abbrev jVxc:=(o (q (a jVI4 jVB)) (q (a jVt jVD)))
abbrev jVxd:=(q (a (a jVTM jV0) jVAM))
abbrev jVxe:=(q (a (a jVLu jV4) jVAd))
abbrev jVXH:=(a jVAc jVR)
abbrev jVfD:=(a jVAc jVC)
abbrev jVN0:=(m 6 jVI)
abbrev jVxf:=(o (q (a (a (a (a (a (a (a (a (a (a jVan jVT) (v 4)) jVN0) (v 9)) jVAR) jVZ) jVB) jVW) jVh) jVr)) (q (a (a (a (a (a (a (a (a (a (a jVUN jVg) jVY) (m (-6) jVI)) jVC) jVAC) jVn) jVD) jVx) jVi) jVc)))
abbrev jVl8:=(b 1 (l (q (a jVId jVAJ))) jVee)
abbrev jVxg:=(a (a (a jVO jVy) (v 8)) (v 6))
abbrev jVxh:=(a (a (a jVb jVa) jVA) jVQ)
abbrev jVfE:=(l (q (a jVf jVR)))
abbrev jVfF:=(a jVp jVU)
abbrev jVxi:=(o (q (a jVp (v 6))) (q jVfF))
abbrev jVl9:=(a (a jVv jVc) (v 5))
abbrev jVxj:=(q (a (a jV9 jV5) jVY))
abbrev jVmA:=(q (a (a jV9 jVr) jVE))
abbrev jVxk:=(q (a (a jVV jVz) jVLn))
abbrev jVxl:=(q (a (a jVV (v 0)) jVCg))
abbrev jVxm:=(q (a (a jVs jVu) jVHy))
abbrev jVmB:=(a (a jVs jVj) jVEA)
abbrev jVmC:=(q (a jVGd jVAF))
abbrev jVfG:=(l (q (a (a (v 3) jVF) jVAn)))
abbrev jVXI:=(a jVz jVf)
abbrev jVxn:=(o jVDX (q (a jVw jVv)))
abbrev jVxo:=(o jVDX (q (a jVJe jVV)))
abbrev jVfH:=(o jVED (q (a jVeb jVAr)))
abbrev jVXJ:=(l (q (a jVF (v 1))))
abbrev jVXK:=(l (q (a (v 1) (v 7))))
abbrev jVmD:=(q (a jVI jVJ))
abbrev jVxp:=(o (q (a jVh jVF)) jVw2)
abbrev jVxq:=(q (a (a (a jVW jVAq) jVE) jVc))
abbrev jVxr:=(o (q (a jVHM jVEH)) (q (a (a (a jVx jVA0) (v 5)) jVr)))
abbrev jVxs:=(o (q (a jVb (v 5))) jVWI)
abbrev jVxt:=(o (q (a (a jVR jV1) jVP)) (q (a jVcs jVY)))
abbrev jVxu:=(q (a (a jVf (v 0)) jVBk))
abbrev jVxv:=(o (q (a (a jVp jVX) jVJl)) (q (a (a jVp jVj) jVBq)))
abbrev jVxw:=(q (a (a jVex jVF) jVr))
abbrev jVxx:=(a (a (a jVDv jVP) (v 4)) (m 16 jVG))
abbrev jVxy:=(a (a (a jVE jVr) jVBl) jVa)
abbrev jVmE:=(q (a jVAh jVT))
abbrev jVmF:=(a (a jVV jVAy) jVj)
abbrev jVxz:=(q (a (a jVs jVAx) (v 0)))
abbrev jVx0:=(q (a (a jVi (v 5)) jVAr))
abbrev jVx1:=(o (q (a jVEg jVAE)) (o (q (a jVHC jVAJ)) (o (q (a jVn (v 5))) (q (a jVAq jVc)))))
abbrev jVfI:=(a (v 1) (v 6))
abbrev jVx2:=(a (a (a jVq (v 3)) (v 9)) (v 1))
abbrev jVx3:=(a (a (a (a (a (a jVed jVu) jVQ) jVAf) jVe) jVAl) jVH)
abbrev jVXL:=(l (q (a (v 5) jVAf)))
abbrev jVx4:=(q (a (a jVd jVAh) jVj))
abbrev jVx5:=(q (a (a jVw jVAk) (v 0)))
abbrev jVx6:=(a (a (a jVLf jVAs) jVQ) jVT)
abbrev jVx7:=(o (q (a jVJy jVGj)) (q (a (a (a jVIi jVAt) (v 6)) jVg)))
abbrev jVx8:=(o (q (a jVWu (v 6))) (q jVfF))
abbrev jVmG:=(q (a jVTK jVZ))
abbrev jVmH:=(a (a jVIr (v 6)) jVAu)
abbrev jVx9:=(a (a (a jVEG (v 4)) (v 9)) (v 1))
abbrev jVyA:=(o (q (a jVDx jVK)) (q (a jVO jVq)))
abbrev jVyB:=(b 4 (b 2 jVc5 (b 3 (l (q (a jVdA jV3))) (l (o jVCj (q (a jVcE jV5)))))) (b 6 (b 5 jVB5 (l (q (a (a (a jVf jV5) jVB) (v 8))))) (b 7 (l (o jVCW (q (a (a (a jVp jV3) jVD) jVA)))) (l (q (a jVGl jVAe))))))
abbrev jVyC:=(q (a (a jVm jVAU) jVH))
abbrev jVmI:=(q (a (a jVm jVn) jVP))
abbrev jVyD:=(q (a (a jVz jVa) jVOx))
abbrev jVyE:=(q (a (a jVz jVj) jVBC))
abbrev jVLW:=(l (q (a jVEQ jVPa)))
abbrev jVfJ:=(l (q (a jVZ jVKz)))
abbrev jVyF:=(q (a (a (a (a (a jVw jVg) (v 8)) (v 2)) jVM) (v 1)))
abbrev jVyG:=(o jVDA (q (a jVJl jVu)))
abbrev jVN1:=(l (q (a jVE5 jVJ3)))
abbrev jVyH:=(o (q (a jVfC jV0)) (q (a (a (a jVc1 jVAW) jVAf) jV0)))
abbrev jVfK:=(l (q (a jVn jVIp)))
abbrev jVyI:=(a (a (a (a jV2 jVA7) jVW) jVt) (v 2))
abbrev jVmJ:=(a (a jV9 jV4) jVH)
abbrev jVmK:=(q (a (a jVd jVs) jVAe))
abbrev jVfL:=(l (q (a jVEw jVBA)))
abbrev jVmL:=(o jVC5 (q jVea))
abbrev jVyJ:=(q (a (a jVf jV4) jVO))
abbrev jVmM:=(q (a (a (a jVv jV4) jVB) (v 8)))
abbrev jVmN:=(o jVCX (q (a (a (a jV9 jV0) jVD) jVA)))
abbrev jVyK:=(a (a (a jVNB jVA4) jVA) jVh)
abbrev jVyL:=(o (q (a jVMD jVEn)) (q (a (a (a jVO4 jVBI) (v 8)) jVi)))
abbrev jVyM:=(o (q (a jVM1 (v 8))) jVR8)
abbrev jVyN:=(q (a (a jVz jVAS) jVH))
abbrev jVyO:=(o jVw7 (q (a (a jVw jVj) jVBC)))
abbrev jVyP:=(q (a (a jVFt jVAK) jVAT))
abbrev jVyQ:=(q (a (a jVT3 jVCE) jVAW))
abbrev jVyR:=(q (a (a jVM9 jVBf) jVAO))
abbrev jVfM:=(l (q (a (a jVa jVAF) jVj)))
abbrev jVfN:=(l (q (a (a jVy jV6) (v 0))))
abbrev jVyS:=(q (a (a jVHY (v 8)) jV7))
abbrev jVyT:=(b 46 (l (q (a (a (a (a (a jVy jVg) (v 8)) (v 2)) jVM) (v 1)))) (l (q jVXE)))
abbrev jVmO:=(q (a jVHc jVBA))
abbrev jVyU:=(a (a (a (a jVAx jVy) jVAo) jVW) jVAE)
abbrev jVyV:=(q (a (a (a (a (a jVAy jVa) jVAz) jVx) jVAJ) jVBi))
abbrev jVyW:=(q (a (a (a (a (a (v 4) jVy) jVAo) jVP) (v 8)) jV7))
abbrev jVyX:=(a (a (a (a jVY jVa) jVAz) (v 3)) jVA)
abbrev jVyY:=(a (a (a (a (v 7) jVy) jVg) jVAU) (v 8))
abbrev jVyZ:=(o (q (a jVfC jVAC)) (q (a (a (a jVc1 jVAU) jVAf) jVAC)))
abbrev jVya:=(q (a (a (a (a (a jVCN jVA7) jVW) jV3) (v 2)) jVAR))
abbrev jVmP:=(q (a jVb jVAL))
abbrev jVmQ:=(q (a jVDc jVFk))
abbrev jVmR:=(q (a jVFt jVAX))
abbrev jVmS:=(a (a (a jVr (v 3)) jVL) (v 1))
abbrev jVmT:=(q (a jVD9 jVEC))
abbrev jVmU:=(a (a (a jVEu jVAF) jVAD) jVBs)
abbrev jVyb:=(o (q (a jVH1 jVL)) (q (a jVU jVk)))
abbrev jVyc:=(a (a (a jVEg jVc) (v 0)) (v 9))
abbrev jVyd:=(o jVDB (q (a jVVo jVz)))
abbrev jVye:=(a (a (a jVO jVz) jVB) (v 8))
abbrev jVyf:=(a (a (a jVb jVu) jVD) jVA)
abbrev jVmV:=(l (o jVCk jVO7))
abbrev jVyg:=(a (a (a jVv jVz) jVB) jVZ)
abbrev jVyh:=(q (a (a (a jV9 jVu) jVD) jVn))
abbrev jVXM:=(l (q (a jVGe jVAf)))
abbrev jVfO:=(l (q (a jV9 jVAT)))
abbrev jVyi:=(q (a (a (a (v 8) jVZ) jVBp) jVw))
abbrev jVyj:=(o (q (a (a jVu jVl) jVD)) (q (a (a (a jVu jVl) jVA) jVAV)))
abbrev jVfP:=(a jVs jVr)
abbrev jVyk:=(a (a (a jVfP (v 8)) (v 3)) jVI)
abbrev jVyl:=(a (a (a (a jVAx jVs) jVAn) jVh) jVAE)
abbrev jVym:=(a (a (a jVab jVAj) jVi) jVAJ)
abbrev jVyn:=(a (a (a (a (v 5) jVs) jVAn) jVY) (v 8))
abbrev jVyo:=(a (a (a (a jVE jVV) jVAj) (v 4)) jVA)
abbrev jVyp:=(a (a (a jVQ4 jVr) jVy) (v 8))
abbrev jVyq:=(o (q (a (a jVHJ jVAn) jVCe)) (q (a jVdh jVCE)))
abbrev jVyr:=(o (q (a (a (a jVEe jVn) jVBl) jVMq)) (q (a jVr jVa)))
abbrev jVys:=(a (a (a jVDn jVn) jVV) jVC)
abbrev jVyt:=(a (a (a jVG jVZ) jVs) (v 9))
abbrev jVfQ:=(o (q (a jVG6 jVL)) (q (a jVv jVk)))
abbrev jVXN:=(a (k 2) jVB)
abbrev jVyu:=(o jVDa (q (a (a jVl jVAt) jVp)))
abbrev jVyv:=(a (a (a jVx jVf) jVD) jVA)
abbrev jVXO:=(l (q (a jVGd jVAP)))
abbrev jVyw:=(q (a (a jVcx jVA4) jV9))
abbrev jVyx:=(q (a (a jVf jVb) jVAe))
abbrev jVmW:=(q (a jVi jVBS))
abbrev jVyy:=(q (a (a jVO jVAF) jVj))
abbrev jVyz:=(q (a (a jVb jV6) (v 0)))
abbrev jVy0:=(q (a (a jVf jVi) jVD))
abbrev jVy1:=(a (a (a jVIG jVi) jVA) jVAV)
abbrev jVy2:=(q (a (a (a (a (a jVb jVo) (v 8)) (v 3)) jVI) (v 2)))
abbrev jVy3:=(a (a (a (a jVAx jVb) jVAe) jVZ) jVAE)
abbrev jVy4:=(b 33 (l (q (a (a (a (a (a jVAy jVO) jVAX) jVn) jVAJ) jVBC))) (l (q (a (a (a (a (a (v 5) jVb) jVAe) jVY) (v 8)) jVAr))))
abbrev jVy5:=(q (a (a (a (a (a jVE jVO) jVAX) (v 4)) jVA) jVAV))
abbrev jVy6:=(q (a (a (a (a (a (v 7) jVb) jVo) jVs) (v 8)) (v 3)))
abbrev jVy7:=(b 39 (l (q (a jVD9 jVDU))) (l (o (q (a (a jVHJ jVAe) jVB3)) (q (a (a jVHJ jVAn) jVBp)))))
abbrev jVy8:=(b 41 (l (q (a jVAi jVU))) (l (o (q (a (a (a jVEe jVg) jVBI) jVHB)) (q (a jVo jVV)))))
abbrev jVy9:=(a (a (a (a (a jVBE jVZ) jVAF) jVAD) jVBs) jVGM)
abbrev jVzA:=(a (a (a jVDn jVh) jVp) jVH)
abbrev jVzB:=(a (a (a jVG jVi) jVf) (v 2))
abbrev jVXP:=(a (k 3) jVD)
abbrev jVfR:=(a jVBE jVB)
abbrev jVmX:=(b 1 jVTy (b 2 (l jVaV) (l (q (a jVp jVI)))))
abbrev jVzC:=(a (a (a jVX jVA2) jVD) jVW)
abbrev jVzD:=(a (a (a jVm jVBD) jVB) jVx)
abbrev jVfS:=(a jVu jVD)
abbrev jVmY:=(o (q jVav) jVTO)
abbrev jVmZ:=(a (a jVd jVS) (v 5))
abbrev jVma:=(q (a (a jVw jVl) jVE))
abbrev jVmb:=(a (a jVa (v 0)) jVCg)
abbrev jVmc:=(q (a (a jVy jVj) jVEA))
abbrev jVmd:=(q (a jVDL jVFk))
abbrev jVme:=(q (a jVDL jVLP))
abbrev jVmf:=(q (a jVUs jVFx))
abbrev jVfT:=(a jVB jVW)
abbrev jVXQ:=(l (q (a jVAP jVO)))
abbrev jVmg:=(a (a (v 3) jVJ) jVA7)
abbrev jVmh:=(q (a jVNE jVBO))
abbrev jVmi:=(q (a jVdM jVAu))
abbrev jVmj:=(q (a (v 5) jVO))
abbrev jVzE:=(a (a (a jVAk jVb) jVAG) jVBk)
abbrev jVzF:=(a (a (a jVAh jVO) jVAA) jVBq)
abbrev jVmk:=(a (a (a jVi (v 4)) jVL) (v 1))
abbrev jVml:=(q (a jVDQ jVEC))
abbrev jVmm:=(q (a jVLP (v 2)))
abbrev jVmn:=(l (o (q (a jVQP jVAe)) (q (a jVD1 jVAX))))
abbrev jVmo:=(l (o (q (a jVFq jVY)) (q (a jVT (v 4)))))
abbrev jVzG:=(b 9 (l (q (a jVFr jVAq))) (l (q (a jVs jVA0))))
abbrev jVzH:=(b 11 (l (q (a jVEw jVEL))) (l (q jVzC)))
abbrev jVzI:=(b 13 (l (o (q (a jVGC jVGI)) (q jVzD))) (l (q jVfS)))
abbrev jVzJ:=(q (a (a jVGW jVB) jVAr))
abbrev jVEd:=(m 64 (v 3))
abbrev jVFg:=(l (q (a (a jVWa jVEd) jVAG)))
abbrev jVXR:=(l (q (a (a (a (a (a (a (a jVEj jVq) (v 5)) jVAI) (v 8)) jVAk) jVEd) jVAH)))
abbrev jVzK:=(q (a (a jVD1 jVW) jVAL))
abbrev jVfU:=(l (q jVIr))
abbrev jVzL:=(a (a (a jVJq jVg) (v 0)) jVFF)
abbrev jVDF:=(m (-96) (v 3))
abbrev jVzM:=(q (a (a (a (a (a (a (a (a (a jVBX jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAA) jVh))
abbrev jVzN:=(q (a (a (a (a (a (a (a (a (a jVBX jV6) (v 2)) jVCF) jVDF) (v 4)) jVCt) jVAJ) jVAD) jVh))
abbrev jVP0:=(a (a jVHk jVAv) (v 2))
abbrev jVfV:=(m (-5) jVT)
abbrev jVzO:=(a (a (a (a (a (a jVP0 jVfV) jVAI) jVB0) jVAj) jVF) jVBP)
abbrev jVzP:=(a (a (a jVGu jVFb) jVAN) jVB9)
abbrev jVzQ:=(a (a (a jVMe jVAI) (v 6)) jVA8)
abbrev jVSt:=(m 64 (v 2))
abbrev jVzR:=(q (a (a jVGz jVh) jVAG))
abbrev jVzS:=(b 5 (l (q (a (a (a (a jVEP jVBR) jVZ) jVAN) jVQ))) (l (q jVFu)))
abbrev jVmp:=(a (a (m 6 (v 3)) jVBq) jVCO)
abbrev jVzT:=(a (a (a jVmp jVo) (v 0)) jVG3)
abbrev jVzU:=(a (a (a (a (a jVAt jVAk) (v 1)) jVCt) jVAy) jVEm)
abbrev jVSu:=(m (-96) (v 2))
abbrev jVmq:=(q (a jVAA jVT))
abbrev jVP1:=(q jVGJ)
abbrev jVzV:=(b 21 (l (q (a (a (a (a (a (a (a (a (a (a jVeI jVEi) jVAN) jVI8) jVGH) jVAi) (v 5)) jVSX) jVAo) jVAD) jVAn))) jVPv)
abbrev jVzW:=(q (a (a jVzQ jVSt) jVAE))
abbrev jVzX:=(b 4 (l (q (a (a (a (a jVEP jVBR) jVT) jVAN) jVQ))) (l (q jVFt)))
abbrev jVzY:=(a (a (a jVmp jVq) (v 0)) jVFX)
abbrev jVN2:=(l jVFV)
abbrev jVXS:=(l (q (a (a jVkg jVEd) jVAG)))
abbrev jVzZ:=(q (a (a (a jVJq jVr) (v 0)) jVEi))
abbrev jVza:=(q (a (a (a (a (a (a (a (a jVP0 (m (-5) jVc)) jVAI) jVB0) jVAX) jVF) jVBP) jVA0) jVE2))
abbrev jVXT:=(a (a jVAa jVBq) jVA8)
abbrev jVzb:=(b 10 (b 5 (b 2 (b 1 jVXS (l (q (a (a jVDk jVS) jVAH)))) (b 3 jVCK (b 4 jVk0 jVGt))) (b 7 (b 6 jVNu jVeF) (b 8 jVCV (b 9 jVCJ jVB1)))) (b 15 (b 12 (b 11 jVEl jVCY) (b 13 (l jVzZ) (b 14 (l (q (a (a (a (a (a (a (a (a (a (a (k 2) jVBO) jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAA) jVZ))) (l (q (a jVAD jVZ)))))) (b 17 (b 16 (l jVza) (l (q (a jVKW jVT)))) (b 18 jVCQ (b 19 (l (q (a (a (a (a (a (a (a (a (a (a jVXT jVFF) jVAN) jVB9) jVE1) jVAe) (v 7)) jVB7) jVAq) jVAP) jVAo))) (l jVDb))))))
abbrev jVMg:=(a (a (k 1) jVB0) jV7)
abbrev jVzc:=(b 4 jVCK (b 5 (l (q (a (a (a jVMg jVW) jVAN) jVA))) jVGt))
abbrev jVMh:=(l (q (a (a jVGJ jVe) (v 4))))
abbrev jVXU:=(a (a (a jVC3 jVPn) jVEA) jVBi)
abbrev jVzd:=(a (a (a (a (a (a jVBI jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF)
abbrev jVMi:=(a (a jVCS jVBq) jVA8)
abbrev jVze:=(a (a (a (a (a (a jVMi jVHT) jVAN) jVB9) jVEb) jVAo) (v 7))
abbrev jVXV:=(l (q (a (a jVD1 jVf) jVAH)))
abbrev jVzf:=(q (a (a jVAe jVv) jVAL))
abbrev jVmr:=(q (a (a (a jVMg jVU) jVAN) jVA))
abbrev jVN3:=(l (q (a (a (k 3) (v 7)) jVAu)))
abbrev jVms:=(a (a (a (a (a (a (a (a jVBS jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAA)
abbrev jVXW:=(l (q (a jVms jVO)))
abbrev jVzg:=(a (a (a jVMi jVMb) jVAN) jVB9)
abbrev jVzh:=(a (a (a (a jVzg jVGF) jVAs) (v 7)) jVB7)
abbrev jVzi:=(a (a (a jVzh jVA4) jVAf) jVA6)
abbrev jVmt:=(l (q (a (a (a jVMg jVS) jVAN) jVA)))
abbrev jVzj:=(b 5 (b 2 (b 1 jVFg jVXR) (b 3 (l jVzK) (b 4 jVCK jVmt))) (b 8 (b 6 jVGt (b 7 jVGx jVfU)) (b 9 jVCY (b 10 jVCU jVCA))))
abbrev jVXX:=(a (a (a jVEN jVPn) jVEA) jVBi)
abbrev jVzk:=(q (a (a (a jVXX jVg) (v 0)) jVFF))
abbrev jVXY:=(a (a (a jVEU jVHk) jVAv) (v 2))
abbrev jVzl:=(a (a (a (a (a (a (a (a jVXY jVfV) jVAI) jVB0) jVAj) jVF) jVBP) jVAt) jVFs)
abbrev jVzm:=(a (a (a (a (a (a (a (a jVMi jVFb) jVAN) jVB9) jVFI) jVAn) (v 7)) jVB7) jVAs)
abbrev jVzn:=(b 16 (b 13 (b 12 jVCP (l jVzk)) (b 14 (l jVzM) (b 15 (l jVzN) (l (q (a jVAP jVh)))))) (b 19 (b 17 (l (q jVzl)) (b 18 (l (q (a jVDr jVZ))) jVCQ)) (b 20 (l (q (a (a jVzm jVAf) jVAq))) (b 21 (l jVCk) jVFQ))))
abbrev jVzo:=(q (a (a (a (a (a (a (a jVM jVGs) jVBs) jVCt) jVAJ) jVB0) jV7) jVU))
abbrev jVzp:=(a (a (a jVg jVKI) jVF) jVBP)
abbrev jVzq:=(q (a (a jVg jVKW) jVF))
abbrev jVzr:=(q (a (a jVDk jVf) jVAH))
abbrev jVSv:=(m 128 (v 3))
abbrev jVzs:=(o jVJx (q (a jVWg (m 64 jVK))))
abbrev jVzt:=(a (a (a (a jVC jVk) jVE) jVF) jVH)
abbrev jVXZ:=(a (a (a (a jVC jVE) jVF) jVBP) jVH)
abbrev jVmu:=(a (a (a (a (a (a (a (a jVP0 (m (-5) jVS)) jVAI) jVB0) jVAt) jVF) jVBP) jVBI) jVFY)
abbrev jVSw:=(a (a (m 148 (v 4)) (m (-16) (v 5))) jV8)
abbrev jVHl:=(m 48 (v 0))
abbrev jVJF:=(m 50 (v 9))
abbrev jVfW:=(l (q (a (a (a (a (a (a (a jVSw (m (-92) jVS)) jVHl) jVJF) (m 50 jVf)) jVCF) jVDF) (m 25 jVO))))
abbrev jVfX:=(l (q (a jVKW jVW)))
abbrev jVXa:=(l (q (a (v 9) (m 16 jVv))))
abbrev jVfY:=(l (q (a jVGv jVBS)))
abbrev jVzu:=(a (a (a (a (a (a (a (a jVGu jVMb) jVAN) jVB9) jVGF) jVAs) (v 7)) jVB7) jVA4)
abbrev jVzv:=(a (a (a jVi jVKI) jVF) jVBP)
abbrev jVzw:=(q (a (a (a jVBc jVi) jVEa) jVF))
abbrev jVmv:=(b 13 jVCV jVBv)
abbrev jVmw:=(a (a (a (a (k 32) jVAy) jVe) jVAI) (v 8))
abbrev jVzx:=(q (a (a jVM jVBP) jVp))
abbrev jVzy:=(a (a (a (a (a (a (a jVSw (m (-92) jVW)) jVHl) jVJF) (m 50 jVf)) jVCF) jVDF) (m 25 jVU))
abbrev jVmx:=(q (a (a jVGr jVKZ) jVCO))
abbrev jVmy:=(o (q (a (a jVHo jVKa) jVBY)) (q (a (a (a (a (a (a (a jVn jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jVs)))
abbrev jVmz:=(o (q (a (a jVi jVAI) (v 8))) jVaG)
abbrev jVzz:=(a (a (a (a (a (a jVEj jVo) (v 5)) jVAI) (v 8)) jVAk) jVEd)
abbrev jVz0:=(q (a (a jVEG jVX) jVAL))
abbrev jVKe:=(m (-8) jVS)
abbrev jVz1:=(a (a (a jVJE jVV) jVAN) jVA)
abbrev jVm0:=(q (a jVGd jVEP))
abbrev jVm1:=(a (a (a (a (a (k 1) jVAy) jVe) jVAI) (v 8)) jV6)
abbrev jVz2:=(o jVED (q (a jVm1 jVVX)))
abbrev jVm2:=(q (a jVC jVO))
abbrev jVfZ:=(l (q (a (a (a jVJq jVR) (v 0)) jVHh)))
abbrev jVz3:=(a (a (a (a (a (a jVBt jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF)
abbrev jVz4:=(a (a (a jVz3 (v 4)) jVAA) jVv)
abbrev jVz5:=(q (a (a (a (a (a (a (a (a jVP0 (m (-5) jVU)) jVAI) jVB0) jVBI) jVF) jVBP) jVCG) jVHZ))
abbrev jVm3:=(a (a (m 21 (v 4)) jVEA) jV8)
abbrev jVz6:=(a (a (a (a (a (a (a (a jVm3 (m (-12) jVU)) jVDi) jVB0) jVHZ) jVHh) jVF) jVBP) jVCG)
abbrev jVz7:=(a (a (a (a (a (a (a jVSw (m (-92) jVU)) jVHl) jVJF) (m 50 jVX)) jVCF) jVDF) (m 25 jVv))
abbrev jVXb:=(a (a (m 76 (v 4)) jVSU) (m (-10) (v 2)))
abbrev jVN4:=(m 20 (v 0))
abbrev jVm4:=(a (a (a (a (a (a (a (a jVGu jVIo) jVAN) jVB9) jVIu) jVA4) (v 7)) jVB7) jVB8)
abbrev jVz8:=(q (a (a jVm4 jVAi) jVBN))
abbrev jVfa:=(l (q (a (a (a jVJE jVv) jVAN) jVA)))
abbrev jVz9:=(a (a (a (k 33) jVAy) jVe) jVAI)
abbrev jVXc:=(l (q (a jVC jVW)))
abbrev jV0A:=(a (a (a (a (a (a (a (a jVBl jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAA)
abbrev jVm5:=(q (a jVAP jVf))
abbrev jV0B:=(a (a (a (a (a (a (a jVSw (m (-92) jVO)) jVHl) jVJF) (m 50 jVV)) jVCF) jVDF) (m 25 jVf))
abbrev jVSx:=(a jVBc (v 7))
abbrev jV0C:=(a (a (a jVSa jVIQ) jVBP) jVx)
abbrev jV0D:=(l (q (a (v 9) (m 16 jVX))))
abbrev jV0E:=(a (a (a jVGu jVHh) jVAN) jVB9)
abbrev jV0F:=(a (a (a (a (a (v 9) jVL) jVE) jVAN) jVA) jVAh)
abbrev jVIR:=(m (-64) (v 3))
abbrev jV0G:=(a (a (a (a (a (a (a (a (k 2) jVBS) jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4))
abbrev jV0H:=(a (a (a (a (a (a (a (a jVm3 (m (-12) jVS)) jVDi) jVB0) jVFY) jVJ8) jVF) jVBP) jVBI)
abbrev jV0I:=(a (a (a (a (a (a (a (a jVXb (m (-44) jVS)) jVN4) jVIO) jVPZ) (m 12 jVh)) jVF) jVBP) jVEn)
abbrev jV0J:=(b 1 (l (q (a (a jVIM jVKZ) jVCO))) (l (o (q (a (a jVFq jVKa) jVBY)) (q (a (a (a (a (a (a (a jVg jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jV9)))))
abbrev jV0K:=(q (a (a jVn jVAI) (v 8)))
abbrev jVSy:=(a jVn jVT)
abbrev jVm6:=(q (a (a (a jVi jVMF) jVF) jVBP))
abbrev jV0L:=(q (a (a (a jVBc jVi) jVDr) jVF))
abbrev jVfb:=(a jVD1 jVV)
abbrev jVfc:=(a jVl jVZ)
abbrev jVm7:=(q (a jVI0 jVEP))
abbrev jVm8:=(l (o jVDJ jVQ0))
abbrev jV0M:=(q (a (a jVS jVEP) jVSv))
abbrev jV0N:=(q (a (a (a (a (a (a (v 9) jVK) jVE) jVAN) jVA) jVAh) jVIR))
abbrev jVm9:=(l (o (q (a (a (a jVIK jVK) jVE) jVY)) jV0N))
abbrev jVfd:=(l (q (a (a (a jVJq jVb) (v 0)) jVGG)))
abbrev jV0O:=(a (a (a (a (a (a (a (a (k 2) jVBl) jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4))
abbrev jVJt:=(m 8 jVV)
abbrev jV0P:=(a (a (a (a (a (a (a (a jVXb (m (-44) jVO)) jVN4) jVIO) jVJt) (m 12 jVW)) jVF) jVBP) jVFY)
abbrev jVnA:=(a (a (a (a (a (a (a (a (a (a jVXT jVHh) jVAN) jVB9) jVGL) jVA6) (v 7)) jVB7) jVBN) jVAf) jVA2)
abbrev jV0Q:=(o (q (a (a jVOs jVKa) jVBY)) (q (a (a (a (a (a (a (a jVOt jVFz) jVBR) jVDi) jVAE) jVB9) jV8) jVz)))
abbrev jV0R:=(q (a (a jVaH jVAI) (v 8)))
abbrev jV0S:=(a (a jVx (m (-8) jVa)) jVF)
abbrev jVXd:=(a (a (k 2) jVAv) jVH)
abbrev jVXe:=(l (q (a jVXd jVc)))
abbrev jV0T:=(o jVCX (q (a jV9 jVW)))
abbrev jV0U:=(o jVFV (q (a jVWg (m 64 jVM))))
abbrev jVnB:=(a (a (k 16) jVHk) jVAv)
abbrev jVnC:=(a (a (a (k 265) (m 148 (v 4))) (m (-16) (v 5))) jV8)
abbrev jV0V:=(a (a (a (k 131) (m 76 (v 4))) jVSU) (m (-10) (v 2)))
abbrev jV0W:=(a (a (a (a (a (a (a (a (a jVMi jVNU) jVAN) jVB9) jVJe) jVBN) (v 7)) jVB7) jVB3) jVAf)
abbrev jV0X:=(q (a (a jVD1 jVf) jVAL))
abbrev jV0Y:=(q (a (a jVSS jVKI) jVIB))
abbrev jVnD:=(b 9 jVGx jVMh)
abbrev jVnE:=(o (q (a jVkk jVEd)) (q (a jVv6 jVEd)))
abbrev jV0Z:=(a (a (a (a (a (a (a (a jVBS jV6) (v 2)) jVCF) jVDF) (v 4)) jVCt) jVAJ) jVAD)
abbrev jVnF:=(q (a jVDr jVW))
abbrev jV0a:=(q (a (a (a (a (a jVID jVH5) jVBP) jVi) (v 9)) jVK))
abbrev jV0b:=(a (a (a (a (a jVM jVGs) jVBs) jV6) (v 2)) jVAT)
abbrev jV0c:=(a (a (a jVn jVNH) jVF) jVBP)
abbrev jV0d:=(q (a (a jVn jVKW) jVF))
abbrev jVnG:=(q (a (a (a jVMg jVf) jVAN) jVA))
abbrev jVnH:=(q (a jVXd jVM))
abbrev jVnI:=(o jVDB (q (a jVx jVZ)))
abbrev jV0e:=(a (a (a (a (a (a (a (a jVCG jV6) (v 2)) jVCt) jVAJ) jVCF) jVDF) (v 4)) jVAA)
abbrev jVnJ:=(q (a jV0e jVU))
abbrev jVfe:=(a (a (a (k 209) (m 148 (v 4))) (m (-16) (v 5))) jV8)
abbrev jV0f:=(a (a (a jVMi jVGG) jVAN) jVB9)
abbrev jV0g:=(a (a (a (a jV0f jVH0) jVA7) (v 7)) jVB7)
abbrev jV0h:=(q (a (a (a (a (a jVS jVGs) jVBs) jV6) (v 2)) jVA0))
abbrev jV0i:=(q (a (a (a (a (a jVl jVFz) jVBR) jVAF) jVH) jVAq))
abbrev jVnK:=(q (a (a jVWa jVEd) jVAH))
abbrev jV0j:=(a (a (a (a (a (a jVEj jVn) (v 5)) jVAI) (v 8)) jVAk) jVEd)
abbrev jVff:=(m (-8) jVf)
abbrev jVfg:=(a jVC jVn)
abbrev jV0k:=(a (a (a jVLT jVn) jVAI) (v 8))
abbrev jVXf:=(a (k 2) jV5)
abbrev jVXg:=(a jVAa jV3)
abbrev jV0l:=(o (q (a jVr jVG)) (q (a jVGg jVJ)))
abbrev jVN5:=(m (-8) jVh)
abbrev jVfh:=(a (k 2) jVZ)
abbrev jV0m:=(o (q (a (k 5) jVY)) (q (a jVBm (v 4))))
abbrev jV0n:=(o jVDb (q (a (a (a (a (a (a (a jVGc jV6) (v 2)) jVAg) jVQ) jVe) jVAN) jVA)))
abbrev jV0o:=(q (a (a jVv5 jVAh) jVIR))
abbrev jVfi:=(l (q (a (a (a jVky jVB7) jVB) jVUH)))
abbrev jVXh:=(o (q (a (a (a (v 9) jVK) jVE) jVY)) jV0N)
abbrev jVnL:=(a (a jVzu jVAf) jVA6)
abbrev jV0p:=(q (a (a jVkg jVEd) jVAH))
abbrev jV0q:=(q (a (a jV0O jVAD) jVf))
abbrev jVnM:=(q (a jVDr jVU))
abbrev jVnN:=(l (o jVCh (q (a (a (a (a (a (a (a jVn jV6) (v 2)) jVAg) jVQ) jVe) jVAN) jVA))))
abbrev jVnO:=(q (a jVGr jVAP))
abbrev jV0r:=(q (a (a jVD1 jVv) jVAH))
abbrev jVnP:=(l (o jVWp (q (a (a (a (a (a (a (a jVWn jVAg) jVAy) jVe) jVAN) jVA) jVAh) jVIR))))
abbrev jVXi:=(l (q (a (a (a jVky jVB7) jVI) jVUH)))
abbrev jVnQ:=(a (a (k 37) (m 21 (v 4))) jVEA)
abbrev jVfj:=(l (q (a jVDr jVO)))
abbrev jV0s:=(a (a (a jV0g jVA2) jVAf) jVA4)
abbrev jV0t:=(q (a (a (a (a (a (a (a jVg jV6) (v 2)) jVAT) jVQ) jVe) jVAN) jVA))
abbrev jVfk:=(a jVr jVF)
abbrev jV0u:=(a (a (a jVGv jVAT) jVJA) jVBs)
abbrev jVfl:=(l (q (a jVSQ jVCr)))
abbrev jV0v:=(q (a (a jVK jVQ) jVe))
abbrev jV0w:=(q (a (a (a (a (a jVK jVAF) jVH) jVAP) jVAx) (v 1)))
abbrev jV0x:=(q (a (a jVGz jVS) jVAG))
abbrev jVnR:=(q (a jVI2 jVZ))
abbrev jV0y:=(l (q (a (v 9) (m 16 jVW))))
abbrev jV0z:=(a (a (a jVn jVKI) jVF) jVBP)
abbrev jV00:=(a (a (a jVBc jVn) jVDr) jVF)
abbrev jV01:=(q (a (a jVT jVLS) jVdK))
abbrev jVnS:=(o jVDa (q jVfc))
abbrev jV02:=(q (a (a (a (a (a (a jVF jVD) (v 4)) jVAI) (v 6)) jVA8) jVSt))
abbrev jVKf:=(m (-16) (v 4))
abbrev jV03:=(a (a (m 148 (v 3)) jVKf) jVBs)
abbrev jV04:=(q (a (a jVGz jVW) jVAG))
abbrev jVXj:=(m (-8) jVO)
abbrev jV05:=(a (a (a jVq jVF) jVXj) jVLP)
abbrev jVnT:=(a (a (k 1) jVAF) jVH)
abbrev jV06:=(o (q jVkv) (q (a (a (a (a (a (a (a jVnT jVAP) jVAx) (v 1)) jVAI) (v 8)) jVAk) jVEd)))
abbrev jV07:=(q (a (a jVzm jVAD) jVAq))
abbrev jV08:=(o (q (a jVQ jVe)) (q (a jVFH (v 1))))
abbrev jV09:=(a (a (a (k 13) jVHk) jVAv) (v 2))
abbrev jVnU:=(q (a jVn jVM))
abbrev jV1A:=(o jVDb (q (a (a (a (a (a (a (a jVr jV6) (v 2)) jVAg) jVQ) jVe) jVAN) jVA)))
abbrev jVnV:=(l (o jVWp (q (a (a (a (a (a (a (a jVWm jVAi) jVAx) (v 1)) jVAI) (v 8)) jVAk) jVEd))))
abbrev jVnW:=(a (a (k 16) jVC) jVH)
abbrev jV1B:=(l (q (a (a (a (a (a (a (a jVnW jVo) jVAI) (v 8)) (v 7)) jVB7) jVL) (m 32 jVc))))
abbrev jV1C:=(a (a (a (a (a (a (v 9) jVM) jVE) jVAN) jVA) jVAh) jVIR)
abbrev jV1D:=(o (q (a (a (a (v 9) jVM) jVE) jVY)) (q jV1C))
abbrev jV1E:=(b 1 (l (o jVCk (q (a (a (a (a (a (a (a jVg jV6) (v 2)) jVAg) jVQ) jVe) jVAN) jVA)))) (l (q (a jVIM jVAP))))
abbrev jV1F:=(q (a (a jVfk jVbU) jVKe))
abbrev jVXk:=(m 8 jVu)
abbrev jV1G:=(a (a (a jVXk jVIQ) jVBP) jVb)
abbrev jV1H:=(q (a (a jV0G jVAA) jVU))
abbrev jV1I:=(a (a (a (a (a (a jVXT jVGG) jVAN) jVB9) jVGF) jVA7) (v 7))
abbrev jV1J:=(o (q jVdw) (q (a (a (a (a (a (a (a jVWm jVAe) jVAx) (v 1)) jVAI) (v 8)) jVAk) jVEd)))
abbrev jV1K:=(q (a (a jVK jVBP) jVp))
abbrev jV1L:=(a (a (a (a (a (a jVnW jVq) jVAI) (v 8)) (v 7)) jVB7) jVI)
abbrev jVnX:=(q (a (a (a jVvw jVB7) jVL) (m 32 jVc)))
abbrev jVP2:=(m 8 jVW)
abbrev jV1M:=(o (q jVdw) (q (a (a (a (a (a (a (a jVWn jVAX) jVAy) jVe) jVAN) jVA) jVAh) jVIR)))
abbrev jV1N:=(o jVED (q (a jVWg jVVX)))
abbrev jVXl:=(m (-8) jVAC)
abbrev jVfm:=(l (q (a (a (a (a jVE (v 2)) (v 6)) jVY) jVj)))
abbrev jVSz:=(l (q (a jVSV jVe)))
abbrev jVfn:=(q (a (a (a (a (a jVAu jVA8) jVBP) jV8) jVQ) jVAI))
abbrev jVnY:=(q (a (a jVAu (v 5)) jVBP))
abbrev jVfo:=(b 1 jVfm (b 2 jVSz (l (o jVfn (o jVnY jVnY)))))
abbrev jV1O:=(q (a (a jVAl jVE) jVB7))
abbrev jV1P:=(a (a (a jV8 jVQ) jVAI) (v 5))
abbrev jV1Q:=(o jV1O (o jV1O (q jV1P)))
abbrev jVDG:=(m 16 (v 1))
abbrev jVfp:=(l (q (a (a (k 7) jVQ) jVDG)))
abbrev jVS0:=(q (a (a (a jV2 jVAl) jVE) jVB7))
abbrev jV1R:=(o jVS0 (q (a (a (a jV2 jVAu) (v 5)) jVBP)))
abbrev jV1S:=(b 4 (l jV1Q) (b 5 jVfp (l jV1R)))
abbrev jVMj:=(a (k 1) jV7)
abbrev jV1T:=(a (a (a (a jVMj jVAG) jVE) jVAN) jVAJ)
abbrev jV1U:=(a (a (a (a jV8 jVAA) (v 5)) jVAI) jVAE)
abbrev jVfq:=(l (q (a jVG jVA)))
abbrev jVS1:=(l (o (q (a jVJ (v 8))) (q jVJ)))
abbrev jVC1:=(m (-16) (v 1))
abbrev jV1V:=(q (a (a jVBc jVI) jVC1))
abbrev jVXm:=(l (o (q (a jVI jVD)) jV1V))
abbrev jV1W:=(b 4 jVS1 (b 5 (l (q (a jVN jVB))) jVXm))
abbrev jVJu:=(l (q (a jVGa jV6)))
abbrev jVS2:=(a jVE jV7)
abbrev jVfr:=(a (v 7) jVH)
abbrev jVP3:=(l (q (a (a (a jVfr jVD) (v 5)) (v 0))))
abbrev jVfs:=(a jVF (v 2))
abbrev jVP4:=(l (q (a (a (a jVfs jVB) jVE) jVj)))
abbrev jVF0:=(l (q (a (v 3) jVE)))
abbrev jVGy:=(m 32 (v 1))
abbrev jVft:=(l (q (a (a (a (a (a jVeQ jVD) jVAI) (v 7)) jVG) jVGy)))
abbrev jVN6:=(a (v 6) jVH)
abbrev jVN7:=(l (q (a jVN6 jVAP)))
abbrev jVS3:=(m (-7) (v 2))
abbrev jVfu:=(a (a (a jVF8 jVBC) jVCg) jVS3)
abbrev jVFh:=(m 96 (v 4))
abbrev jVFi:=(m (-80) (v 1))
abbrev jVS4:=(l (q (a (a (a (a (a (a (a jVfu jVAA) jVAh) jVFh) jVFi) jVAN) jVQ) jVB9)))
abbrev jVnZ:=(q (a (a (k 7) jVD) jVDG))
abbrev jVF1:=(m (-32) (v 4))
abbrev jVfv:=(q (a (a jVA8 (v 7)) jVF1))
abbrev jVKg:=(l jVfv)
abbrev jVna:=(q (a (a jVAv jVF) jVGw))
abbrev jVLX:=(l jVna)
abbrev jVE4:=(l (q jVj))
abbrev jV1X:=(b 19 jVKg (b 20 jVLX jVE4))
abbrev jVHm:=(m (-8) (v 1))
abbrev jVnb:=(q (a (a jVBE (v 9)) jVHm))
abbrev jVnc:=(q (a (a (k 3) jVC) jVEp))
abbrev jVXn:=(a (k 2) jV8)
abbrev jVKh:=(m (-10) (v 4))
abbrev jV1Y:=(q (a (a (k 1) jVAl) jVBF))
abbrev jV1Z:=(q (a (a jVAc jVAu) jVDP))
abbrev jVXo:=(o jV1Y jV1Z)
abbrev jV1a:=(b 1 (l (q jV1T)) (l (q jV1U)))
abbrev jVfw:=(l (q (a jV7 jVj)))
abbrev jVFj:=(l (q jVJw))
abbrev jV1b:=(q (a (a jVAc jVDP) jVAu))
abbrev jV1c:=(q (a (a (k 1) jVBF) jVAl))
abbrev jVMk:=(l (o jV1b jV1c))
abbrev jVXp:=(l (q (a (a (k 8) jVQ) jVDG)))
abbrev jV1d:=(b 4 (l jV1Q) (b 5 jVXp (l jV1R)))
abbrev jVnd:=(b 3 jVfq (b 4 jVS1 jVXm))
abbrev jVfx:=(q (a (a jVBc jVB) jVC1))
abbrev jVne:=(l (q (a (a (k 8) jVD) jVDG)))
abbrev jVnf:=(b 15 (l jVfx) jVne)
abbrev jV1e:=(q (a (a jVcn jVC) jVHm))
abbrev jV1f:=(q (a (a jVcm (v 9)) jVEp))
abbrev jV1g:=(a (a (a jVMj jVAH) jVE) jVAN)
abbrev jVng:=(l (q (a jVI jVA)))
abbrev jVMl:=(l (o (q (a jVN (v 8))) (q jVN)))
abbrev jV1h:=(a (a (a (a (v 3) jVAN) jVA8) (v 7)) jVF1)
abbrev jVfy:=(l (q (a jV1h jVAF)))
abbrev jVfz:=(l (q (a (a (k 8) jVk) jVDG)))
abbrev jVnh:=(q (a jVZq jVC1))
abbrev jVN8:=(l (o (q (a jVL jVJ)) jVnh))
abbrev jVf0:=(l (q (a jVG jVAA)))
abbrev jVIS:=(l (q (a jVHs jVAG)))
abbrev jVMm:=(l (q (a (a (a jVfr jVJ) (v 5)) (v 0))))
abbrev jVMn:=(l (q (a (a (a jVfs jVG) jVE) jVj)))
abbrev jVXq:=(l (q (a (a (a (a (a jVeQ jVJ) jVAI) (v 7)) jVI) jVGy)))
abbrev jV1i:=(a (a (a (a jVP jVAI) jVAv) jVF) jVGw)
abbrev jVf1:=(l (q (a jV1i jV6)))
abbrev jVIT:=(l (q (a jVN6 jVAf)))
abbrev jV1j:=(a (a (a (a (a (a jVfu jVAD) jVAh) jVFh) jVFi) jVAN) jVQ)
abbrev jVS5:=(q (a (a jVBc jVG) jVC1))
abbrev jVXr:=(l (q (a (a (k 8) jVJ) jVDG)))
abbrev jVLY:=(m (-8) (v 4))
abbrev jVni:=(l (o jV1c jV1b))
abbrev jVXs:=(l (q (a jVEj jVAE)))
abbrev jVXt:=(b 1 (l (o (q (a jVB jVC)) jVfx)) (b 2 jVXs jVBr))
abbrev jVP5:=(l (q (a (a (a jVfs (v 9)) jVE) jVj)))
abbrev jVf2:=(l (q (a (a jV2 jVAu) jVe)))
abbrev jV1k:=(a (a (a (a (a jVA8 jVAk) jVF1) jV8) jVC) jVAI)
abbrev jV1l:=(b 7 jVf2 (b 8 jVF0 (l (o (q jV1k) (o jVfv jVfv)))))
abbrev jV1m:=(q (a (a (a jV8 jVC) jVAI) (v 7)))
abbrev jV1n:=(l (o jVna (o jVna jV1m)))
abbrev jVXu:=(l (q (a jVN6 jVAA)))
abbrev jVP6:=(q (a (a (a jV2 jVAv) jVF) jVGw))
abbrev jV1o:=(a (a (a jV2 jVA8) (v 7)) jVF1)
abbrev jVf3:=(a (k 32) jVAv)
abbrev jVS6:=(m 64 (v 1))
abbrev jVf4:=(l (q (a (a (a (a jVf3 jVN) jVAI) jV7) jVS6)))
abbrev jVXv:=(l (q (a (a jVAr (v 7)) jVF1)))
abbrev jVf5:=(l (q (a (a jVCS jVB) jVC1)))
abbrev jVf6:=(a jVAc jVj)
abbrev jVf7:=(a (k 1) (v 0))
abbrev jVS7:=(a (k 2) jV7)
abbrev jV1p:=(o (q (a jVM jVq)) (q (a jVM jV8)))
abbrev jV1q:=(a (a (a jVMj jVAL) jVE) jVAN)
abbrev jV1r:=(a (a (a jV8 jVAP) (v 5)) jVAI)
abbrev jV1s:=(o (q (a jVr (v 8))) jVDb)
abbrev jV1t:=(q (a (a (k 8) jVg) jVDG))
abbrev jV1u:=(o (q (a jVT jVN)) (q (a (a jVBc jVT) jVC1)))
abbrev jVKi:=(a (k 1) jV8)
abbrev jVnj:=(a (a (a (a jVKi jVAL) jVE) jVAI) jVAA)
abbrev jVnk:=(a (a (a (a jV7 jVAP) (v 5)) jVAN) jVAG)
abbrev jVnl:=(q (a jVZ jVD))
abbrev jV1v:=(o (q (a jVn jVB)) jVCh)
abbrev jVP7:=(l (q (a jVGz jVAH)))
abbrev jVnm:=(q (a (a (a jVfr jVN) (v 5)) (v 0)))
abbrev jVnn:=(q (a (a (a jVfs jVI) jVE) jVj))
abbrev jVno:=(a (a (a (a jVf3 jVo) jVAI) jV7) jVS6)
abbrev jV1w:=(a (a (a jVeQ jVN) jVAI) (v 7))
abbrev jV1x:=(q (a (a jV1w jVc) jVGy))
abbrev jVf8:=(l (q (a (a jVCS jVI) jVC1)))
abbrev jV1y:=(o (q (a jVEX (v 8))) (q (a jVB jVA)))
abbrev jVP8:=(a jV2 jV8)
abbrev jV1z:=(a (a (a jVP8 jVAP) (v 5)) jVAI)
abbrev jVnp:=(a (a (a (a jV7 jVAL) jVE) jVAN) jVAJ)
abbrev jVnq:=(l (q (a (a (a (a jVFc (v 2)) (v 6)) jVY) jVj)))
abbrev jV10:=(a (a (a (a (a (a (k 2) jVAu) jVA8) jVBP) jV8) jVQ) jVAI)
abbrev jVP9:=(q (a (a (a (k 1) jVAu) (v 5)) jVBP))
abbrev jV11:=(b 2 jVSz (l (o (q jV10) (o jVP9 jVP9))))
abbrev jV12:=(o jVS0 (o jVS0 (q (a (a (a jVKi jVQ) jVAI) (v 5)))))
abbrev jVnr:=(q (a (a (a jVAc jVAl) jVE) jVB7))
abbrev jVQA:=(l (o jVnr jVnY))
abbrev jV13:=(b 1 (l (q (a (a (a (a jVL1 jVAG) jVE) jVAN) jVAJ))) (b 2 (l (q (a (a (a (a jVXn jVAA) (v 5)) jVAI) jVAE))) jVfq))
abbrev jV14:=(q (a (a jVFc jV7) jVAG))
abbrev jVQB:=(l (q (a jVL1 jVj)))
abbrev jVXw:=(a (a (k 1) (v 7)) jVH)
abbrev jVf9:=(l (q (a (a (a jVXw jVD) (v 5)) (v 0))))
abbrev jVgA:=(a jVK3 (v 2))
abbrev jVXx:=(l (q (a (a (a jVgA jVB) jVE) jVj)))
abbrev jVIU:=(l (q (a jVLN jVE)))
abbrev jV15:=(q (a (a (a (a (a (a (k 17) jVH) jVD) jVAI) (v 7)) jVG) jVGy))
abbrev jVns:=(a (a (a jVFS jVBC) jVCg) jVS3)
abbrev jVnt:=(q (a (a (a (a (a (a (a jVns jVAA) jVAh) jVFh) jVFi) jVAN) jVQ) jVB9))
abbrev jVS8:=(q (a (a (a (k 1) jVA8) (v 7)) jVF1))
abbrev jVGR:=(l jVS8)
abbrev jVXy:=(a jVAc (v 0))
abbrev jV16:=(a (a (a jVL1 jVAH) jVE) jVAN)
abbrev jVXz:=(l (q (a jVk jVG)))
abbrev jV17:=(a (a (a jVKi jVAH) jVE) jVAI)
abbrev jV18:=(a (a (a jV7 jVAD) (v 5)) jVAN)
abbrev jVgB:=(o (q (a jVq (v 9))) jVFV)
abbrev jVnu:=(q (a (a (a jVXw jVJ) (v 5)) (v 0)))
abbrev jVnv:=(q (a (a (a jVgA jVG) jVE) jVj))
abbrev jV19:=(q (a (a (a (a (a (a (k 17) jVH) jVJ) jVAI) (v 7)) jVI) jVGy))
abbrev jV2A:=(o jVS5 (q (a (a jVQ (v 2)) jVAT)))
abbrev jVgC:=(l (q (a (a (a (v 6) jVJ) (v 7)) jVK)))
abbrev jV2B:=(a (a (a (a (a (a jVns jVAD) jVAh) jVFh) jVFi) jVAN) jVQ)
abbrev jVS9:=(l (q (a (a (k 7) jVJ) jVDG)))
abbrev jVHI:=(l jVP6)
abbrev jVnw:=(q (a jVfR jVHm))
abbrev jVnx:=(q (a jVXP jVEp))
abbrev jVgD:=(a jVAc jV7)
abbrev jVny:=(a (a jVQd jVJ) (v 5))
abbrev jVnz:=(a (a jVZh jVG) jVE)
abbrev jVX0:=(o jV1Z jV1Y)
abbrev jV2C:=(o (q (a (a (a (a (a (k 6) (v 2)) jVB) jVE) jVA) jVDG)) (q (a (a (a (a (a jVCN jVH) jVD) (v 5)) (v 8)) jVC1)))
abbrev jVn0:=(q (a jVL jVC))
abbrev jV2D:=(a (a (a (a (k 2) jVA8) jVAk) jVF1) jV8)
abbrev jVMo:=(q (a (a (a jVAc jVAv) jVF) jVGw))
abbrev jVn1:=(l (o jVMo jVfv))
abbrev jV2E:=(q (a (a jVK jVAN) jVk))
abbrev jV2F:=(b 4 (l (o jVFV (q (a (a jVq jVAI) jVL)))) (l (q jVY4)))
abbrev jVn2:=(a (a (a (a jVL1 jVAL) jVE) jVAN) jVAJ)
abbrev jV2G:=(a (a (a jVXn jVAP) (v 5)) jVAI)
abbrev jVn3:=(q (a (a (k 8) jVr) jVDG))
abbrev jV2H:=(q (a (a jVBc jVc) jVC1))
abbrev jV2I:=(o (q (a jVc jVN)) jV2H)
abbrev jVgE:=(l (q (a jVI jVAD)))
abbrev jVgF:=(l (q (a (a (a jVXw jVN) (v 5)) (v 0))))
abbrev jVgG:=(l (q (a (a (a jVgA jVI) jVE) jVj)))
abbrev jVn4:=(q (a jVN6 jVAn))
abbrev jV2J:=(a (a (a (a (a (a jVns jVAP) jVAh) jVFh) jVFi) jVAN) jVQ)
abbrev jV2K:=(a (a (a jVAc (v 3)) (v 5)) (v 7))
abbrev jV2L:=(o (q (a (a (a (a (a jVP (v 5)) (v 9)) (v 2)) jVN) jVB)) (q (a (a (a (a (a jVLN jVE) jVC) jVH) jVI) jVD)))
abbrev jVX1:=(m (-32) (v 1))
abbrev jV2M:=(a (a (a jVFR (v 5)) jVH) jVX1)
abbrev jV2N:=(a (a (a jVDv jVE) (v 2)) jVGy)
abbrev jVgH:=(m (-10) (v 1))
abbrev jV2O:=(o (q (a jVo (v 8))) jVED)
abbrev jVn5:=(a (a (a (a jVf3 jVq) jVAI) jV7) jVS6)
abbrev jVn6:=(a (a (a (a jVKi jVAP) (v 5)) jVAI) jVAE)
abbrev jV2P:=(a (a (a jV8 jVAL) jVE) jVAI)
abbrev jV2Q:=(o (q (a jVPj (v 8))) (q (a jVXN jVA)))
abbrev jVn7:=(b 1 jVBr jVCD)
abbrev jV2R:=(q (a (a jVGN jV8) jVAy))
abbrev jVn8:=(q (a (a (a jVP8 jVQ) jVAI) (v 5)))
abbrev jVn9:=(o jVfn (o jVP9 jVn8))
abbrev jVgI:=(o jVS0 (o jVS0 jVn8))
abbrev jVX2:=(l (q (a (a (a (a jV7 jVAH) jVE) jVAN) jVAJ)))
abbrev jV2S:=(l (q (a (a (a (a jVKi jVAD) (v 5)) jVAI) jVAE)))
abbrev jVoA:=(b 1 jVX2 (b 2 jV2S jVng))
abbrev jV2T:=(a (a (a (a jVam jVAN) jVA8) (v 7)) jVF1)
abbrev jVQC:=(l (q (a jV2T jVAF)))
abbrev jV2U:=(b 5 (b 4 jVEl jVMl) (b 6 jVQC jVXz))
abbrev jVoB:=(q (a jVS2 jVAH))
abbrev jVoC:=(b 13 jVMm jVMn)
abbrev jVoD:=(a (a (a (a jVDv jVH) jVJ) jVAI) (v 7))
abbrev jVoE:=(a (a jVoD jVI) jVGy)
abbrev jV2V:=(a (a (a (a jVHV jVAI) jVAv) jVF) jVGw)
abbrev jVN9:=(l (q (a jV2V jV6)))
abbrev jVoF:=(b 1 jVE4 jVFj)
abbrev jV2W:=(b 3 (l jV2R) (b 4 jVfm jVSz))
abbrev jV2X:=(a (a (a jV7 jVAG) jVE) jVAN)
abbrev jV2Y:=(q (a (a (a (a (a (a jVDv jVH) jVD) jVAI) (v 7)) jVG) jVGy))
abbrev jVoG:=(l (o (q (a jVL jVN)) (q (a jVJO jV8))))
abbrev jV2Z:=(q (a (a jVBc jVK) jVC1))
abbrev jV2a:=(b 5 (l (q (a (a (k 8) jVq) jVDG))) (l (o (q (a jVK jVD)) jV2Z)))
abbrev jVoH:=(a (a (a (a jVf3 jVk) jVAI) jV7) jVS6)
abbrev jVX3:=(l (q (a jVN6 jVAi)))
abbrev jV2b:=(b 1 jVfm (b 2 jVSz (l (o jVfn (o jVP9 jVP9)))))
abbrev jV2c:=(b 3 jV2b (b 4 (l jVgI) (b 5 jVfp jVQA)))
abbrev jVoI:=(b 1 jVFj jVE4)
abbrev jVOA:=(a jVAc jV8)
abbrev jV2d:=(a (a (a jVOA jVAH) jVE) jVAI)
abbrev jVIV:=(l (q (a jVMj jVj)))
abbrev jV2e:=(a (a (a jVHP jVBC) jVCg) jVS3)
abbrev jV2f:=(b 3 jV2b (b 4 (l jVgI) (b 5 jVXp jVQA)))
abbrev jVoJ:=(q (a jVOv (v 0)))
abbrev jV2g:=(o (q (a jVJ1 jVj)) (q (a jVNC jVE)))
abbrev jV2h:=(q (a (a jVTw jVAN) jVD))
abbrev jVgJ:=(o jVmD (q (a jVLc jV8)))
abbrev jVgK:=(o jVn0 jVnh)
abbrev jVoK:=(q (a (a (a jVfr jVC) (v 5)) (v 0)))
abbrev jVoL:=(q (a (a (a (a (a (a (a jV2e jVAF) jVAh) jVFh) jVFi) jVAN) jVQ) jVIj))
abbrev jV2i:=(q (a (a jVBc (v 9)) jVC1))
abbrev jV2j:=(q (a (a (k 8) jVC) jVDG))
abbrev jV2k:=(o (q (a jVQU jVEp)) (q (a jVQV jVHm)))
abbrev jV2l:=(q (a (a jVFw jV8) jVAF))
abbrev jV2m:=(o (q jV1k) (o jVS8 jVS8))
abbrev jV2n:=(o jVP6 (o jVP6 (q (a (a (a jVP8 jVC) jVAI) (v 7)))))
abbrev jV2o:=(q (a (a jVCS (v 9)) jVC1))
abbrev jV2p:=(b 1 (l (q jVnp)) (l (q jVn6)))
abbrev jVoM:=(l (o (q (a jVk (v 8))) jVJx))
abbrev jVoN:=(q (a (a (a (a (a jVLN jVAN) jVA8) (v 7)) jVF1) jVAF))
abbrev jVoO:=(l (o (q (a jVo jVB)) jVED))
abbrev jV2q:=(q (a (a jV1w jVL) jVGy))
abbrev jVoP:=(a (a (a (a (a jVMe jVAI) jVAv) jVF) jVGw) jV6)
abbrev jV2r:=(o jV1V (q (a (a jVQ (v 2)) jVAg)))
abbrev jVoQ:=(a (a (a jVLg jVBC) jVCg) jVS3)
abbrev jVoR:=(q (a (a (k 7) jVN) jVDG))
abbrev jVX4:=(m (-3) (v 0))
abbrev jVX5:=(m 3 (v 0))
abbrev jV2s:=(a (a (a jV8 jVAH) jVE) jVAI)
abbrev jV2t:=(b 5 (l (q (a (a (a (a jVMj jVAD) (v 5)) jVAN) jV6))) (l (q (a jVK jVC))))
abbrev jVgL:=(l (q (a (a (a (a (a (a (a jVoQ jVAD) jVAh) jVFh) jVFi) jVAN) jVQ) jVD6)))
abbrev jVoS:=(a (a jVG4 jV7) jVAH)
abbrev jV2u:=(a (a (a jVAc jVFw) jV8) jVAF)
abbrev jV2v:=(a (a (a (a (a (a jVoQ jVAF) jVAh) jVFh) jVFi) jVAN) jVQ)
abbrev jVoT:=(o (q (a jVK jVk)) (q (a jVQP jV8)))
abbrev jV2w:=(q (a (a (k 8) jVo) jVDG))
abbrev jVoU:=(l (o (q (a jVM jVJ)) (q (a (a jVBc jVM) jVC1))))
abbrev jVoV:=(q (a jVN6 jVAe))
abbrev jVoW:=(q (a (a jVCS jVG) jVC1))
abbrev jV2x:=(o (q (a jVJ jVAG)) (q (a jVHO jVAA)))
abbrev jV2y:=(q (a (a jVG jVAN) jVD))
abbrev jVgM:=(l (q (a (a (a (a jVS7 jVAH) jVE) jVAN) jVAJ)))
abbrev jVgN:=(l (q (a (a (a (a jVP8 jVAD) (v 5)) jVAI) jVAE)))
abbrev jVX6:=(l (q jVLt))
abbrev jVX7:=(l (q (a jVam jVE)))
abbrev jVX8:=(l (q (a (a (a (k 3) jVAr) (v 7)) jVF1)))
abbrev jVgO:=(a (a (a jVH3 jVBC) jVCg) jVS3)
abbrev jVgP:=(l (q (a (a (a (a (a (a (a jVgO jVAD) jVAh) jVFh) jVFi) jVAN) jVQ) jVD6)))
abbrev jVoX:=(a (a (a (a jVOA jVAL) jVE) jVAI) jVAA)
abbrev jVoY:=(a (a (a (a (a (k 3) jV7) jVAP) (v 5)) jVAN) jVAG)
abbrev jVX9:=(l (q (a jVS7 jVj)))
abbrev jV2z:=(a (a (a (k 1) (v 6)) jVN) (v 7))
abbrev jV20:=(o (q (a jVUP jVHm)) (q (a jVUO jVEp)))
abbrev jV21:=(b 1 (l (q (a jVN (v 0)))) (l (o (q (a jVI jVj)) (q (a jVEE jVE)))))
abbrev jV22:=(b 3 (l (q (a (a jVJL jVAN) jVN))) (l (q (a (a (k 2) jVq) jV7))))
abbrev jVTA:=(o (q jVfD) (q jVGO))
abbrev jV23:=(a (a (a (k 2) jVAu) (v 5)) jVBP)
abbrev jV24:=(b 1 jVnq (b 2 jVSz (l (o (q jV10) (o (q jV23) (q jV23))))))
abbrev jV25:=(o jVnr (o jVnr (q jV1P)))
abbrev jV26:=(a (a (a jVAa jVAl) jVE) jVB7)
abbrev jVgQ:=(a (a (a jVJ7 jVBC) jVCg) jVS3)
abbrev jVOB:=(q (a (a (a (k 2) jVA8) (v 7)) jVF1))
abbrev jV27:=(a (a (a (a (a (a jVgQ jVAP) jVAh) jVFh) jVFi) jVAN) jVQ)
abbrev jVoZ:=(o (q jVPj) (q jVXN))
abbrev jV28:=(o (q (a jVN jVAH)) (q (a jVEE jVAD)))
abbrev jV29:=(a (a (a (a (a (a jVgQ jVAA) jVAh) jVFh) jVFi) jVAN) jVQ)
abbrev jV3A:=(o (q (a jVE9 (v 0))) (q (a (v 2) jVj)))
abbrev jV3B:=(a (a (a jVgA (v 9)) jVE) jVj)
abbrev jV3C:=(a (a (a (a (a (a jVgQ jVAF) jVAh) jVFh) jVFi) jVAN) jVQ)
abbrev jV3D:=(o (q (a jVA jVB)) (q (a jVCy jVD)))
abbrev jV3E:=(q (a (a (a jVO jVA6) jVA) jVh))
abbrev jV3F:=(q (a (a (a jVb jVBX) (v 8)) jVi))
abbrev jV3G:=(q (a (a jVf jVZ) (v 3)))
abbrev jV3H:=(q (a (a jVp jVn) jVP))
abbrev jVoa:=(o (q (a (a jVp jVAW) jVH)) jV3H)
abbrev jV3I:=(a (a (a jVV jV1) jVB) (v 8))
abbrev jVob:=(l (o jVCv (q (a (a (a jVs jVt) jVD) jVA))))
abbrev jVYA:=(l (q (a jVG4 jVAH)))
abbrev jVoc:=(a (a jVFt jVAC) jVAL)
abbrev jVgR:=(l (q (a jVFu jVAT)))
abbrev jVgS:=(l (q (a (v 8) jVAi)))
abbrev jVQD:=(l (q (a jVEe jVAg)))
abbrev jVod:=(q (a (a jVM9 jVBt) jV0))
abbrev jV3J:=(q (a (a jVt jVm) jVAo))
abbrev jVoe:=(q (a jVXE jVAz))
abbrev jVof:=(q (a jVx jVCL))
abbrev jVog:=(a (a jVu0 jVM) (v 1))
abbrev jVoh:=(l (o jVCk (q (a jVTt jVBR))))
abbrev jVoi:=(q (a (a (a (a jVZU jVg) jVAR) (v 8)) (v 2)))
abbrev jVoj:=(q (a (a (a (a (a jVF jVX) jVT) jVAC) jVA) jVH))
abbrev jV3K:=(b 48 (b 47 jVDI jVDl) (b 49 jVDe (b 50 jVCu jVN1)))
abbrev jVok:=(a (a (a (a (a jVg jVAC) (v 7)) (v 5)) jVAD) jV3)
abbrev jVol:=(q (a jVAf jVa))
abbrev jV3L:=(a (a (a jVz jVg) (v 8)) (v 2))
abbrev jV3M:=(q (a (a (a (a (a jVY jVu) jVAz) (v 3)) jVA) jV8))
abbrev jVYB:=(m (-3) jVt)
abbrev jV3N:=(o (q (a jVb (v 8))) jVWI)
abbrev jV3O:=(a (a (a jVJ6 jVA6) jVA) jVh)
abbrev jV3P:=(o (q (a jVM3 jVFs)) (q (a (a (a jVMv jVBX) (v 8)) jVi)))
abbrev jV3Q:=(a (a (a (a (a (a jVeD (v 9)) jVB3) jVAi) jVDY) jV5) jVGk)
abbrev jV3R:=(o (q (a jVEg jVM)) (q (a jVV jVo)))
abbrev jVom:=(q (a jVAJ jVK))
abbrev jV3S:=(o (q (a jVg (v 4))) (q jVLs))
abbrev jV3T:=(a (a (a jVY jVJ) jVAt) jVU)
abbrev jV3U:=(q (a (a jVO jVi) jVAF))
abbrev jV3V:=(q (a (a jVb jVh) jV6))
abbrev jVon:=(q (a jVu jVw))
abbrev jVMp:=(m (-8) jVT)
abbrev jVYC:=(a jVM jVA2)
abbrev jVQE:=(l (q (a (v 8) jVAf)))
abbrev jVoo:=(q (a jVEe jVAT))
abbrev jVop:=(a (a jV3 jVAF) jVj)
abbrev jV3W:=(q (a (a jV5 jV6) (v 0)))
abbrev jVOC:=(m 9 (v 9))
abbrev jV3X:=(a (a (a (k 9) jVFs) jVA4) jVAR)
abbrev jV3Y:=(a (a (a jVA5 jVBx) jVG) (v 9))
abbrev jV3Z:=(a (a (a jVBK jVBa) jVJ) jVC)
abbrev jV3a:=(o (q (a jVBL (v 9))) (q (a jVBL jVBZ)))
abbrev jV3b:=(q (a (a (v 1) jVB) jVAf))
abbrev jVoq:=(q (a jVDc jVCs))
abbrev jVor:=(q (a jVDc jVMp))
abbrev jVIW:=(m (-1) jVCq)
abbrev jVTB:=(m (-2) jVDE)
abbrev jV3c:=(o jVMX (q (a jVAp jVB4)))
abbrev jV3d:=(a (a (a jVBW jVY) jVGQ) jVBp)
abbrev jV3e:=(a (a (a (k 3) jVB4) (v 4)) jVDE)
abbrev jV3f:=(q (a (a jVUW jVC) jVBQ))
abbrev jVQF:=(m (-2) jVCq)
abbrev jV3g:=(q (a (a jVBb jVAA) jVj))
abbrev jV3h:=(q (a (a jVCC jVAG) (v 0)))
abbrev jV3i:=(q (a (a jVA1 (v 9)) jVAr))
abbrev jV3j:=(a (a (a jVCC jVy) (v 9)) (v 3))
abbrev jV3k:=(q (a (a (k 1) jVBw) jVBk))
abbrev jVgT:=(a jVy jVCq)
abbrev jVYD:=(m 2 jVDE)
abbrev jV3l:=(q (a (a jVBW jVGQ) jVP))
abbrev jVgU:=(m (-7) jV0)
abbrev jVYE:=(a jVAc jVt)
abbrev jV3m:=(a (a (a jVCC jVz) (v 9)) (v 3))
abbrev jV3n:=(a (a (a jVAx jV1) jV6) jVBA)
abbrev jV3o:=(a (a (a jVAy jVt) jVAF) jVBC)
abbrev jV3p:=(a (a (a jVz jVCq) (v 8)) (v 6))
abbrev jV3q:=(q (a (a jVeD jVA4) jVx))
abbrev jV3r:=(q (a (a jVK4 jVBI) jVW))
abbrev jV3s:=(a (a (a jVBj jVs) (v 9)) (v 3))
abbrev jVOD:=(m (-2) jVC9)
abbrev jV3t:=(a (a (a jVBL jVz) (v 9)) (v 3))
abbrev jV3u:=(a (a (a jVz jVBz) (v 8)) (v 6))
abbrev jV3v:=(o jVMX (q (a jVAp jVAM)))
abbrev jV3w:=(a (a (a jVb jVBZ) (v 6)) (v 4))
abbrev jVgV:=(m (-16) (v 9))
abbrev jVos:=(q (a jVDL jVgV))
abbrev jVYF:=(l (q (a jVPf (m 16 (v 9)))))
abbrev jV3x:=(q (a (a (k 3) jVo) jVDo))
abbrev jVYG:=(l (q (a jVgV (v 2))))
abbrev jVot:=(o (q jVFc) (q (v 5)))
abbrev jVou:=(l (o (q (a jVDQ (m 16 (v 9)))) (q (a jVLD jVgV))))
abbrev jVgW:=(o (q (a jVQ jVAH)) (q (a jVFH jVAD)))
abbrev jV3y:=(o (q (a jVBU jVi)) (q (a (k 4) jVh)))
abbrev jV3z:=(o jVW2 (q (a (a jVS jVw) jVh)))
abbrev jV30:=(a (a (a jVW jVw) (v 8)) (v 6))
abbrev jV31:=(a (a (a jVx jVd) jVA) jVQ)
abbrev jV32:=(q (a (a jVf jV3) (v 4)))
abbrev jV33:=(q (a (a jVp jV5) jVY))
abbrev jV34:=(q (a (a jVv jVm) jVLn))
abbrev jV35:=(q (a (a jV9 jVX) jVHy))
abbrev jVov:=(q (a jVc jVD6))
abbrev jV36:=(q (a (a jVW6 jVBl) jVa))
abbrev jVow:=(q (a jVi jVBu))
abbrev jVox:=(a (a jVV jVAh) jVj)
abbrev jV37:=(o (q (a (a jVd jVi) jVA)) (q (a (a (a jVd jVi) jVQ) jVAl)))
abbrev jV38:=(q (a (a (a (a (a jVs jVo) (v 6)) (v 4)) jVI) (v 3)))
abbrev jV39:=(o jVC5 (q (a jVF9 jVv)))
abbrev jV4A:=(o (q (a jVEg jVAT)) (o (q (a jVHC jVAf)) jVli))
abbrev jV4B:=(o (q (a jVNw jVFC)) (q (a jVW8 jVCe)))
abbrev jVoy:=(q (a jVr jVDo))
abbrev jV4C:=(a (a (a (a (a (a jVeq jVu) (v 7)) jVs) jVAD) jVe) jVAv)
abbrev jV4D:=(o (q (a jVs jVAT)) (q (a jVHC jVAf)))
abbrev jV4E:=(o (q (a jVF5 jVAE)) (q (a jVh jVAJ)))
abbrev jVgX:=(a jVd jVBn)
abbrev jVoz:=(q (a jVgX jVAM))
abbrev jVgY:=(a jVw jVBd)
abbrev jVo0:=(l (o jVDX (q (a jVgY jVAd))))
abbrev jVo1:=(a (a jVy jVAM) jVz)
abbrev jVo2:=(a (a jVa jVAd) jVu)
abbrev jVo3:=(q (a jVHc jVA4))
abbrev jV4F:=(q (a (a (a jV3 jVBn) jVA) jVv))
abbrev jV4G:=(q (a (a (a jV5 jVBd) (v 8)) jV9))
abbrev jV4H:=(o (q (a jV4 (v 8))) (q jVYw))
abbrev jV4I:=(q (a (a jVAC jVAU) jVUn))
abbrev jV4J:=(q (a (a jVAR jVAK) jVVi))
abbrev jV4K:=(q (a (a jVAR jVj) jVBC))
abbrev jVTC:=(a jVU jVBH)
abbrev jVgZ:=(a jVHU jVBO)
abbrev jVo4:=(q (a jVFt jVBX))
abbrev jVga:=(a (v 8) jVv)
abbrev jVgb:=(l (q (a (a jVga jVEo) jVA1)))
abbrev jVgc:=(a jVA jV9)
abbrev jVgd:=(l (q (a (a jVgc jVDs) jVAZ)))
abbrev jVge:=(l (q (a (a jVAM jVAW) jVA2)))
abbrev jVgf:=(l (q (a jVau jVBD)))
abbrev jVgg:=(l (q (a jVz jVF4)))
abbrev jVgh:=(l (q (a jVm jVd)))
abbrev jVYH:=(l (q (a (a jVAO jVAF) jVj)))
abbrev jVOE:=(l (q (a jVGT jVBS)))
abbrev jV4L:=(o (q (a jVUZ jVJ)) (q (a (a jVUZ jVA) jV8)))
abbrev jV4M:=(a (a (a jVAW jVR) (v 8)) (v 2))
abbrev jVo5:=(a (a jV4M jVO) (v 1))
abbrev jVgi:=(l (q (a jVAU jV0)))
abbrev jVgj:=(l (q (a jVJb jVBA)))
abbrev jV4N:=(o jVFW (q (a jVML jVAC)))
abbrev jV4O:=(q (a (a jVm jVAL) (v 0)))
abbrev jVYI:=(l (q (a (v 3) jVV)))
abbrev jVQG:=(l (q (a (a (a jVA8 jVs) jVAE) jVBB)))
abbrev jVQH:=(l (q (a (a (a jVAv jVV) jVAJ) jVBi)))
abbrev jVo6:=(a (a (a (a (a jVAx jVAW) jVA2) jVX) jVAE) jVBB)
abbrev jVgk:=(l (q (a (a (a (a (a jVAy jVAO) jVBD) jVm) jVAJ) jVBi)))
abbrev jVgl:=(l (q (a (a (a (a (a (v 4) jVAW) jVA2) jVP) (v 8)) jV7)))
abbrev jVgm:=(l (q (a (a (a (a (a jVY jVAO) jVBD) (v 3)) jVA) jV8)))
abbrev jVgn:=(l (q (a (a (a (a (a (v 7) jVAW) jVR) jVBH) (v 8)) (v 2))))
abbrev jVo7:=(a (a (a (a (a jVF jVAO) jVU) jVAb) jVA) jVH)
abbrev jVgo:=(l (q (a jVAZ jVj)))
abbrev jVYJ:=(l (q (a jVA1 (v 0))))
abbrev jVgp:=(l (q (a (a jVm jVCc) jVAW)))
abbrev jVYK:=(l (q (a jVAb jVAp)))
abbrev jVgq:=(l (q (a jVBH jVAY)))
abbrev jVYL:=(m (-20) jVAB)
abbrev jV4P:=(a (a (a jVON jVYL) jVAE) jVDt)
abbrev jVYM:=(a jVR jVAb)
abbrev jVgr:=(a jVYM (v 7))
abbrev jV4Q:=(a (a (a (a (a (m 9 jVV) jVm) (m (-10) jVAB)) jVA) jVB0) jVAW)
abbrev jV4R:=(a (a (a jVJt jVm) (m (-8) jVAB)) jVAJ)
abbrev jVgs:=(a (a (a jVHB jVB3) jVAS) jVHH)
abbrev jV4S:=(a (a (a jVBl jVB3) jVAB) jVAJ)
abbrev jV4T:=(q (a (a jVV jV6) (v 3)))
abbrev jV4U:=(a (a (a (a (a (m 118 jVV) (m (-74) jVX)) (m 20 (v 8))) (m (-54) jVAO)) (m 1888 jVAb)) (m 19 jVAQ))
abbrev jV4V:=(a (a (a jVY5 jV6) jVEo) (v 8))
abbrev jV4W:=(q (a (a jVAC jVf) (v 3)))
abbrev jV4X:=(q (a (a jVAR jVAp) jVH))
abbrev jV4Y:=(q (a (a jVAR jVp) jVP))
abbrev jVgt:=(l (q (a (a jVAW jV6) (v 0))))
abbrev jVo8:=(q (a jVAK jVBB))
abbrev jV4Z:=(o (q (a (k 7) jVJ)) (q (a jVBc jVG)))
abbrev jVYN:=(a jV9 jVAZ)
abbrev jV4a:=(a (a (a jVIG jVAW) jVL) jV9)
abbrev jVgu:=(a jVAa jVt)
abbrev jVYO:=(l (q (a jVEG jVAt)))
abbrev jVYP:=(a jVx jVAQ)
abbrev jVgv:=(a jVD1 jVAz)
abbrev jV4b:=(o (q (a jVEU jVJ)) (q (a jVE7 jVG)))
abbrev jV4c:=(q (a (a jVV jVAp) jVCa))
abbrev jVo9:=(a (a jVAK jVAF) jVj)
abbrev jVpA:=(q (a jVGT jVBt))
abbrev jVpB:=(a (a (a jVA8 jVw) jVAE) jVBB)
abbrev jVpC:=(a (a (a jVAv jVd) jVAJ) jVBi)
abbrev jV4d:=(a (a (a (k 9) jVIF) jVCE) jVAd)
abbrev jV4e:=(b 1 (l (q (a jVFe jVAA))) (l (q (a jV4 jVAG))))
abbrev jVpD:=(a (a jVEG jVi) jVBO)
abbrev jVpE:=(q (a jVEQ jVFI))
abbrev jVpF:=(q (a jVZg jVFs))
abbrev jVpG:=(q (a jVW jVA4))
abbrev jVpH:=(q (a jVJK jVBI))
abbrev jVgw:=(l (q jVYC))
abbrev jVgx:=(l (q (a jVEG jVBD)))
abbrev jVpI:=(q (a jVK jVBN))
abbrev jVpJ:=(q (a jVD1 jVBS))
abbrev jVgy:=(a jVc jVB8)
abbrev jVpK:=(q (a jVHU jVCG))
abbrev jV4f:=(a (a (a jVA8 jV1) jVAE) jVBB)
abbrev jV4g:=(a (a (a jVAv jVt) jVAJ) jVBi)
abbrev jV4h:=(o (q (a (a (a jVM jVh) jVA7) jVX)) (q (a (a (a jVLs jVW) jVA4) jVX)))
abbrev jV4i:=(q (a (a jVYC jVc) jVX))
abbrev jVgz:=(a (a (a jVLs jVK) jVBN) jVX)
abbrev jV4j:=(q (a (a jVgy jVM) jVX))
abbrev jV4k:=(o (q (a jVHo jVf)) (q (a jVZ jVp)))
abbrev jV4l:=(o (q (a jVq jVBS)) (q (a jVG1 jVBN)))
abbrev jVpL:=(o (q (a (k 8) jVD)) (q (a jVCS jVB)))
abbrev jV4m:=(o (q (a (a (a (a jVE9 (v 3)) jVL) jVFs) jVb)) (q (a (a (a jVEQ jVk) jVFI) jVO)))
abbrev jV4n:=(o (q (a jVEt jVb)) (q (a jVk jVO)))
abbrev jV4o:=(q (a (a jV3 jVCe) jVAY))
abbrev jV4p:=(q (a (a jV5 jVCL) jVAp))
abbrev jV4q:=(o (q (a jVAC jVD)) (q (a jVbN jVt)))
abbrev jV4r:=(a (a (a jVAW jVAY) jVD) jVA)
abbrev jV4s:=(a (a (a jVAK jVCe) jVA) jVu)
abbrev jV4t:=(a (a (a jVAU jVCL) (v 8)) jVz)
abbrev jV4u:=(o (q (a jVAS (v 8))) (q jVbR))
abbrev jVg0:=(a jVV jVBK)
abbrev jVg1:=(a (a jVK jVZ) jVAs)
abbrev jV4v:=(q (a (a jVD1 jVn) jVAt))
abbrev jVg2:=(a (a (v 8) jVu) jVFv)
abbrev jV4w:=(q (a (a (a jVA jVz) jVFO) jVBM))
abbrev jV4x:=(q (a (a jVAQ jVAF) jVj))
abbrev jV4y:=(o (q (a (a jVAY jV1) jVD)) (q (a (a (a jVAY jV1) jVA) jV8)))
abbrev jV4z:=(q (a (a jVAR (v 8)) jV7))
abbrev jVpM:=(a (a jVAm jVs) (v 8))
abbrev jV40:=(q (a (a (a (a (a jVAx jVAm) jVBp) jVa) jVAE) jVBB))
abbrev jV41:=(q (a (a (a (a (a jVAy jVAQ) jVBl) jVy) jVAJ) jVBi))
abbrev jV42:=(q (a (a (a (a (a (v 4) jVAm) jVBp) jVP) (v 8)) jV7))
abbrev jV43:=(q (a (a (a (a (a jVY jVAQ) jVBl) (v 3)) jVA) jV8))
abbrev jV44:=(q (a (a (a (a (a (v 7) jVAm) jVs) jVBK) (v 8)) (v 2)))
abbrev jV45:=(q (a (a jVy jVDH) jVAm))
abbrev jV46:=(q (a (a jVa jVGq) jVAQ))
abbrev jV47:=(a (a (a jV2 jVCI) jVa) jVAb)
abbrev jV48:=(a (a (a jVBT jVz) (v 8)) (v 2))
abbrev jV49:=(q (a (a (a jVOG jVL) jVA2) jVV))
abbrev jVYQ:=(l (q (a (v 4) jVAi)))
abbrev jVg3:=(l (q (a (v 7) jVAe)))
abbrev jVYR:=(a jVM jVAs)
abbrev jVg4:=(l (q (a jVE jVAT)))
abbrev jVg5:=(l (q (a jVY jVAg)))
abbrev jVg6:=(l (q (a jVF jVAX)))
abbrev jV5A:=(o (q (a jVBU jVn)) (q (a (k 4) jVZ)))
abbrev jVpN:=(l (o (q (a jVEW jVk)) (q (a jVF8 jVL))))
abbrev jVpO:=(l (q (a jVHQ jVAA)))
abbrev jVYS:=(l (q (a jVz jVAG)))
abbrev jV5B:=(b 1 jVpO (b 2 jVYS jVCz))
abbrev jVpP:=(q (a jVEQ jVCs))
abbrev jVpQ:=(q (a jVD1 jVA0))
abbrev jVpR:=(q (a jVM jVA7))
abbrev jVpS:=(q (a jVEG jVBO))
abbrev jVpT:=(q (a jVAA jVV))
abbrev jVpU:=(q (a jVE5 jVCM))
abbrev jVpV:=(q (a (a jVK jVAq) jVO))
abbrev jVpW:=(o (q (a (a jVAs jVO) jVK)) (q (a (a jVA7 jVO) jVK)))
abbrev jV5C:=(a (a (a (m 23 jVV) (m (-17) jVX)) (m 14 (v 8))) (m 90 (v 9)))
abbrev jV5D:=(o (q (a jVBE jVi)) (q (a (k 3) jVh)))
abbrev jV5E:=(o (q (a jVAc jVl)) jVPS)
abbrev jVpX:=(l (o (q (a jVo jVBO)) (q (a jVIb jVA7))))
abbrev jV5F:=(o (q (a jVHq jVA0)) (q (a jVK jVAq)))
abbrev jV5G:=(o (q (a jVAc jVx)) (q jVGd))
abbrev jVpY:=(l (o (q (a jVHL jVAG)) (q (a jVu jVAA))))
abbrev jVpZ:=(l (o (q (a (k 5) jVo)) (q (a jVBm jVM))))
abbrev jV5H:=(o (q (a (k 21) jVF)) (q (a jVJM (v 7))))
abbrev jV5I:=(o (q (a (a jVBc jVN) jVU)) (q (a (a (k 7) jVI) jVR)))
abbrev jVpa:=(q (a jVD4 jVS))
abbrev jVpb:=(q (a jVD3 jVl))
abbrev jVpc:=(q (a jVEU jVl))
abbrev jVpd:=(q (a jVE7 jVS))
abbrev jV5J:=(o (q (a jVEW jVl)) (q (a jVF8 jVS)))
abbrev jV5K:=(o (q (a (k 28) jVl)) (q (a jVLg jVS)))
abbrev jV5L:=(o (q (a (k 30) jVl)) (q (a jVJ7 jVS)))
abbrev jV5M:=(o jVDX (q (a jVgY jVAW)))
abbrev jVg7:=(l (q (a jVy jVB)))
abbrev jV5N:=(q (a (a jVy jVAO) jVz))
abbrev jV5O:=(q (a (a jVa jVAW) jVu))
abbrev jV5P:=(a (a (a jVt jVAW) jVB) (v 8))
abbrev jV5Q:=(a (a (a jV1 jVAO) jVD) jVA)
abbrev jV5R:=(q (a (a jVU jVAd) jVAP))
abbrev jV5S:=(q (a (a jVJy jVAM) jVCm))
abbrev jV5T:=(q (a (a jVga jVDR) jVAS))
abbrev jV5U:=(b 32 (l (q (a (a jVgc jVC0) jVAB))) (b 33 (l (q (a (a jVAO jV4) jVA2))) (l (q (a (a jVAW jV0) jVBD)))))
abbrev jVpe:=(a (a jV0 jVAF) jVj)
abbrev jVpf:=(a (a jV4 jV6) (v 0))
abbrev jV5V:=(q (a (a (a (a (a jV4 jVR) (v 8)) (v 2)) jVW) (v 1)))
abbrev jV5W:=(a (a (a (a jVAx jV4) jVA2) jVX) jVAE)
abbrev jV5X:=(b 56 (l (q (a (a (a (a (a jVAy jV0) jVBD) jVm) jVAJ) jVBi))) (l (q (a (a (a (a (a (v 4) jV4) jVA2) jVP) (v 8)) jV7))))
abbrev jV5Y:=(b 58 (l (q (a (a (a (a (a jVY jV0) jVBD) (v 3)) jVA) jV8))) (b 59 (l (q (a (a (a (a (a (v 7) jV4) jVR) jVAd) (v 8)) (v 2)))) (l (q (a (a (a (a (a jVF jV0) jVU) jVAM) jVA) jVH)))))
abbrev jV5Z:=(q (a (a jVm jVDZ) jV4))
abbrev jV5a:=(q (a (a jVR jVAM) jVAL))
abbrev jV5b:=(o (q (a (k 44) jVE)) (q (a (k (-45)) (v 5))))
abbrev jV5c:=(q (a (a jVIi jVAM) jVCm))
abbrev jV5d:=(q (a (a jVKB jVAd) jVCa))
abbrev jV5e:=(o (q (a (k 33) jVk)) (q (a jVOg jVL)))
abbrev jV5f:=(q (a (a jVGW jVAM) jVCm))
abbrev jV5g:=(q (a (a jVLf jVAd) jVCa))
abbrev jVpg:=(q (a jVIl jVV))
abbrev jVph:=(q (a jVTM jVd))
abbrev jVpi:=(a (a jVPU (v 8)) jV7)
abbrev jVpj:=(q (a jVJC jVV))
abbrev jVpk:=(q (a jVHU jVBX))
abbrev jVpl:=(q (a jVE jVAj))
abbrev jV5h:=(a (a (a (a jVi jVT) jVK) jVA6) jVA3)
abbrev jVg8:=(a jVX jVAD)
abbrev jVpm:=(q (a jVg8 jVj))
abbrev jVpn:=(q (a (a jVm jVAH) (v 0)))
abbrev jVpo:=(q (a jVF jVA0))
abbrev jV5i:=(a (a (a jVSy jVK) jVA7) jVAZ)
abbrev jV5j:=(a (a (a jV1 jVAM) jVD) jVA)
abbrev jV5k:=(a (a (a jVAc jV3) jVBn) jVA)
abbrev jV5l:=(o (q (a (a (k 3) jV5) jVHv)) (q (a (a (a jVXf jVBd) (v 8)) jV9)))
abbrev jV5m:=(o (q (a (a (k 3) jV4) (v 8))) (q jVYw))
abbrev jV5n:=(b 20 (l (q jVg8)) (b 21 (l (q (a jVIs jVAH))) jVLr))
abbrev jVg9:=(l (q (a jVEQ jVAi)))
abbrev jVYT:=(l (q (a jVE5 jVAg)))
abbrev jV5o:=(q (a (a jVYR jVc) jVAQ))
abbrev jVhA:=(a (a (a jVQT jVL) jVA7) jVAQ)
abbrev jV5p:=(q (a (a (a jVc jVA6) jVM) jVAQ))
abbrev jV5q:=(q (a (a (a (k 1) (v 5)) jVr) jVAh))
abbrev jV5r:=(q (a (a jVE jVc) jVAk))
abbrev jV5s:=(q (a (a jVO jVAy) jVj))
abbrev jV5t:=(q (a (a jVb jVAx) (v 0)))
abbrev jV5u:=(q (a (a (a (a (a jVAu jVb) jVAD) jVM) jVA8) jVBY))
abbrev jV5v:=(q (a (a (a (a (a jVAl jVO) jVAH) jVo) jVAv) jVCO))
abbrev jV5w:=(q (a (a jVo jVBS) jVb))
abbrev jV5x:=(o jVCW (q (a jVd2 jVO)))
abbrev jV5y:=(a (a (a jVHq jVf) (v 5)) jVB9)
end ProximityPrize.SubmissionBinaryLower.uhf

namespace ProximityPrize.SubmissionBinaryLower.ubP
section
local infixl:75 " >>>ₙ " => Nat.shiftRight
local infixl:75 " <<<ₙ " => Nat.shiftLeft
local infixl:70 " %ₙ " => Nat.mod
local infixl:65 " +ₙ " => Nat.add
def uCON (d w q t : Nat) : Nat → Nat → Nat :=
 Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
  (fun _ rest k =>
    let g := k %ₙ (1 <<<ₙ t)
    let large := Nat.beq (g+ₙ1) (1 <<<ₙ t)
    let gap := bif large then (k >>>ₙ t) %ₙ (1 <<<ₙ d) else g
    let rem := k >>>ₙ (bif large then t+ₙd else t)
    let wid := bif Nat.beq q 0 then w else bif Nat.beq (rem %ₙ 2) 0 then q else w
    let u := bif Nat.beq q 0 then rem else rem >>>ₙ 1
    gap +ₙ (((u %ₙ (1 <<<ₙ wid)) +ₙ 1) <<<ₙ d) +ₙ (rest (u >>>ₙ wid) <<<ₙ (d+ₙw)))
abbrev jU (h k : Nat) : Gap74.Tree :=
 let d := (h >>>ₙ 7) %ₙ 16
 let w := h >>>ₙ 20
 Gap74.Tree.s d (d+ₙw) (h%ₙ128) (uCON d w ((h >>>ₙ 15)%ₙ32) ((h >>>ₙ 11)%ₙ16) (h%ₙ128) k)
end
end ProximityPrize.SubmissionBinaryLower.ubP

namespace ProximityPrize.SubmissionBinaryLower.uhf
abbrev uL:=ubP.Gap74.Tree.s 6 7 2
abbrev uR:=ubP.Gap74.Tree.s 5 8 9
abbrev uU:=ubP.Gap74.Tree.s 6 9 8
abbrev uP0:=ubP.jU 5282445
abbrev uP1:=ubP.jU 5282446
abbrev uP2:=ubP.jU 5282453
abbrev uP4:=ubP.jU 5313039
abbrev uP7:=ubP.jU 5315089
abbrev uP8:=ubP.jU 5315096
abbrev uP9:=ubP.jU 5315230
end ProximityPrize.SubmissionBinaryLower.uhf
