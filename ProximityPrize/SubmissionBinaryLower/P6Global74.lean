import ProximityPrize.SubmissionBinaryLower.FlatLocalB78
import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
set_option Elab.async false
set_option linter.all false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h5:=0x301c6e554a4ee0551cb61ec42712c42808bb824f004b3a11022ee093c012cf0780000083c7d222838d6e46a759409541a0000039ab9ce6a0c0000009496257105822ee093c012ce82808bb824f004b3c1208bb824f004b3a0801bae27db192950300dd713ed8c94a8141177049e0096740820f3e52eb64f52030360af20dab6d50101177049e009678040007239ec1193400
private def _h6:=0x876f856b4d3f10582381adfdfc74040ab56225c4c75384214045dc12780259c42608bb824f004b388481b4f3f9f93175b08808bb824f004b3a1001177049e0096741e00000316aeeccc83942569fb05e0df9068000015a05ad6720c000000dee1382841608bb824f004b38828045dc12780259d0481d7e2033532a2a060180e372aa527740a0d1943768070d48106f6bdf120c70370181a3286ed00e1aa010002ad5b886972400
private def _h7:=0x5a4a58f2337f60b03afc4066a654502a8e5b0f621389610a022ee093c012ce42608bb824f004b390902469aa2a19747c22022ee093c012cf0800000083c7d22241c6b72353aca04a906800000e6ae739a418000001292c4ae10581177049e00967414045dc12780259d0381bae27db1929440a08bb824f004b3902091a6a8a865d1e406045dc12780259d008000e473d82326400
private def _h8:=0xf3fd995135e6c10881384ed8b9de984201384ed8b9de9810782709db173bd3041c000009ff9c20d106a97d3ff33dd39c4180000015c0443b10580000009eb9d49c14186628ee8563e10482709db173bd3041009c276c5cef4c10382709db173bd3040c1384ed8b9de981028ea3b228b66f2040804e13b62e77a610181384ed8b9de9840403920111f21c090080015b130076c4400
private def _h9:=0x1d905c002893d1cc042601c2fa042458b81ecc1a00000054160000067c141d905c040e1d905c040c0ec82e040a0ec82e040603a49de40200031d2c00
private def _hS:=0x13826e4d89a93423c4748e1332344648c11722c4548a1132244448810f21c4348610b2144248410720c41482094126248809001fe2447f08e11a3f47e0fb1f43e47c0f61ea3d0798f21e21fc780eb1d43a4740e71cc394720e21c21c43806f0dc1b43606b0d41a4340670cc194320630c41843005f0bc1742e05b0b43806f8de0b21602b8560aa150299320a41442804f1ba3702704d0984c49804a25e36c6d04808e1186c8d81ae114220d60861082084025c0fc6a83e07a0f01d83a0700dc1a0330640c41802f05c0b41602b0540a41402704808c1102103e0780e8d41a60700d81a0320600b81602a050098120220400780e01a03005809010018020d200600800800
private def _hT:=0x18b314624c418730c614c2183304604c017f2fc5f4be12a2585ecbd1372f25e0921772ec5d4ba1732c257caf15d2b65c8b89702de5b8b695a2b255cab1552d8550b59522a24849011d2385408c11722c454899122224408790c2164288490820e418829042064084a093124404800ff12023c4708d1fa3f07d93e2d43e87c8f81ee3d87a8f41e63c87893d0fe3ac738e61ca390710e10e21b83686c0d61a8348680ce198328640c6188308600be1782e85c0b6168700df1bc1642c0570ac1502804f1ba3702704d09812c6d8da09011c230d91b035c228441ac10c210410800fc6a83d0780ec1d0390680cc190310600bc1702d0580ac1502804e098120230440840f81e03a3506981c0360680c81802a050098120220400780e01a0300580800c014020d200600800800
private def _hU:=0x39e73ae71cdb9a732e61cbb9672ae51c9b92722e41c7b8e71ae31c5b8a7125f9c438770ce14e827d56ee11c1b82702e0182a6b29e59c6427e6fedf8b11612be578ae95c2b6df5be37b6f4de5bc3776ec568ac9572ac554b61542a65acc69522a24849011f23c4748e13f2365408d11923045c8b1152264488891021e4388690c216428849085d841c8310520840c81094126248809001fe2447f09011e238468fd1f83ec9f16a1f43e47c0f71ec3d47a0f31e43c49e87f1d69d1398e21c21c43786e3426803686c0d61a8348680ce198328640c6188308600be1782e85c0b6168700df1bc1642c0570ac1542a0510a013c6e8dc09c1306d8da09011c230d91b035c228441ac10c210410800fc6a83e07a0f01d83a0720e01b8360680cc190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d1a834c0e01b0340640c01702c0540a0130240440800f01c0340600b010018028d200600800800
set_option linter.all false
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000
namespace ProximityPrize.SubmissionBinaryLower.ubP.Trace75
open Int.Internal.Linear
open Lean (RArray)
abbrev At:=RArray Expr
def sign (c:Context) (a:At) (l:ℕ):Prop :=
 if l%2=0 then 0<=(a.get (l/2)).denote c else (a.get (l/2)).denote c<0
def inv (i:ℕ):=if i%2=0 then i+1 else i-1
theorem inv_sign {c a i} (h:sign c a i):¬sign c a (inv i):=by
 have e:inv i/2=i/2:=by unfold inv;split<;>omega
 unfold sign at *
 rw [e]
 unfold inv
 split_ifs at *<;>omega
def mask:ℕ→ℕ→ℕ
 | 0,_=>0
 | n+1,q=>2^(q%1024)|||mask n (q/1024)
def someLit (c:Context) (a:At):ℕ→ℕ->Prop
 | 0,_=>False
 | n+1,q=>sign c a (q%1024)\/someLit c a n (q/1024)
abbrev Sat (c:Context) (a:At) (q:ℕ):=someLit c a (q%256) (q/256)
abbrev bits (q:ℕ):=mask (q%256) (q/256)
theorem mlit {c a n q}:someLit c a n q↔∃ i,(mask n q).testBit i/\sign c a i:=by
 induction n generalizing q with
 | zero=>simp [someLit,mask]
 | succ n ih =>
   simp only [someLit,mask,ih,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
   constructor
   · rintro(h|⟨i,u,v⟩)
     ·exact⟨_,Or.inl rfl,h⟩
     ·exact⟨i,Or.inr u,v⟩
   · rintro⟨i,(rfl|u),v⟩
     ·exact Or.inl v
     ·exact Or.inr ⟨_,u,v⟩
def litCode (a:At) (l:ℕ):Code :=
 let z:=encode (a.get (l/2))
 if l%2=0 then inc z (atom 1) else mul (-1) z
theorem badlit {c a l} (h:¬sign c a l):Can c (litCode a l):=by
 have p:=enc_ok (a.get (l/2))
 unfold sign at h
 unfold litCode
 dsimp only
 split_ifs at * with s
 · refine⟨_,p.total (atom_ok 1),?_⟩
   rw [eval_ok]
   change _ + 1 * (1:ℤ)<=0
   omega
 · refine⟨_,p.scale (-1),?_⟩
   rw [eval_ok]
   omega
def addUp (a:At) (k:ℕ):ℕ→ℕ→ℕ->Code
 | 0,_,_=>atom 0
 | n+1,q,w=>inc (mul (↑(w%k)) (litCode a (q%1024))) (addUp a k n (q/1024) (w/k))
theorem au_ok {c a k n q w} (h:¬someLit c a n q):Can c (addUp a k n q w):=by
 induction n generalizing q w with
 | zero=>exact zero_ok _
 | succ n ih =>
  exact combine (w%k) (badlit (fun t=>h (Or.inl t))) (ih (fun t=>h (Or.inr t)))
def thCheck (a:At) (q w:ℕ):Bool :=
 uzV (addUp a (2^(w%128)) (q%256) (q/256) (w/128))
theorem th_ok {c a q w} (t:thCheck a q w):Sat c a q:=by
 by_contra h
 exact excess (au_ok h) t
abbrev DB:=RArray ℕ
def resolve (db:DB) (top:ℕ):ℕ→ℕ→ℕ->Bool
 | 0,_,_=>false
 | n+1,r,m =>
  let j:=r%65536
  let t:=bits (db.get j)
  let diff:=t^^^(t&&&m)
  let i:=diff.log2
  decide (j<top)&&(diff==0||(diff==2^i&&resolve db top n (r/65536) (m|||2^(inv i))))
theorem res_ok {db top n r m c a} (good:∀ j,j<top->Sat c a (db.get j))
    (pass:resolve db top n r m)
    (block:∀ i,m.testBit i->¬sign c a i):False:=by
 induction n generalizing r m with
 | zero=>contradiction
 | succ n ih =>
   simp only [resolve,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at pass
   obtain⟨j,t,w⟩:=mlit.mp (good _ pass.1)
   let lit:=bits (db.get (r%65536))
   let d:=lit^^^(lit&&&m)
   have tm:m.testBit j=false:=by
     cases h:m.testBit j
     ·rfl
     ·exact(block j h w).elim
   have td:d.testBit j=true:=by
     change lit.testBit j=true at t
     simp [d,Nat.testBit_xor,Nat.testBit_and,t,tm]
   rcases pass.2 with eq|⟨eq,cont⟩
   · change d=0 at eq
     simp [eq] at td
   · change d=2^d.log2 at eq
     have e:d.log2=j:=by
       conv at td=>lhs;arg 1;rw [eq]
       simpa [Nat.testBit_two_pow] using td
     apply ih cont
     intro i h
     change (m|||2^(inv d.log2)).testBit i=true at h
     simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,e] at h
     rcases h with v|rfl
     ·exact block i v
     ·exact inv_sign w
def units (db:DB):ℕ→ℕ
 | 0=>0
 | n+1 =>
  let q:=db.get n
  if q%256=1 then units db n|||2^(inv (q/256%1024)) else units db n
theorem units_ok {db:DB} {c a} (n:ℕ)
  (good:∀ j,j<n->Sat c a (db.get j)) :
  ∀ i,(units db n).testBit i->¬sign c a i:=by
 induction n with
 | zero=>simp [units]
 | succ n ih =>
   have u:=ih (fun j h=>good j (Nat.lt_succ_of_lt h))
   intro i h
   simp only [units] at h
   split at h
   next e =>
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with t|rfl
    ·exact u i t
    · have q:=good n (Nat.lt_succ_self n)
      unfold Sat at q
      rw [e] at q
      exact inv_sign (q.resolve_right id)
   next=>exact u i h
def rpCheck (db:DB) (nu j q w:ℕ) :=
 decide (nu<=j)&&resolve db j (w%4096) (w/4096) (bits q|||units db nu)
theorem rp_ok {db nu j q w c a} (good:∀ i,i<j->Sat c a (db.get i))
  (p:rpCheck db nu j q w):Sat c a q:=by
 by_contra h
 simp only [rpCheck,Bool.and_eq_true,decide_eq_true_eq] at p
 apply res_ok good p.2
 intro i t
 simp only [Nat.testBit_or,Bool.or_eq_true] at t
 rcases t with t|t
 ·exact fun u=>h (mlit.mpr ⟨i,t,u⟩)
 ·exact units_ok nu (fun j lt=>good j (lt_of_lt_of_le lt p.1)) i t
def know (c:Context) (a:At) (db:DB):ℕ->Prop
 | 0=>True
 | n+1=>Sat c a (db.get n)/\know c a db n
theorem pre_ok {c a db n} (t:know c a db n):∀ i,i<n->Sat c a (db.get i):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
  ·exact t.1
  ·exact ih t.2 _ hl
def checkAt (a:At) (db wt:DB) (nu nt j:ℕ) :=
 if j<nt then thCheck a (db.get j) (wt.get j)
 else rpCheck db nu j (db.get j) (wt.get j)
def chunk (a:At) (db wt:DB) (nu nt st:ℕ):ℕ->Bool
 | 0=>true
 | n+1=>chunk a db wt nu nt st n&&checkAt a db wt nu nt (st+n)
theorem append {c a db wt nu nt st n} (chk:chunk a db wt nu nt st n)
   (left:know c a db st):know c a db (st+n):=by
 induction n with
 | zero=>exact left
 | succ n ih =>
  simp only [chunk,Bool.and_eq_true,checkAt] at chk
  have u:=ih chk.1
  refine And.intro ?_ u
  split at chk
  ·exact th_ok chk.2
  ·exact rp_ok (pre_ok u) chk.2
theorem close (a:At) (db wt:DB) (ns nu nt n:ℕ) (chk:chunk a db wt nu nt ns (n+1))
  (end0:db.get (ns+n)=0) (c:Context) (start:know c a db ns):False:=by
 have u:Sat c a (db.get (ns+n)):=(append chk start).1
 rw [end0] at u
 exact u
def fc{α:Type}(x:ℕ)(f:ℕ→α):α:=Nat.rec (f 0) (fun n _=>f (Nat.succ n)) x
theorem fce{α:Type}(x:ℕ)(f:ℕ→α):fc x f=f x:=by cases x<;>rfl
def lC(a:At)(l:ℕ):Code:=
 let z:=FastSumHigh73.encode (a.get (l/2))
 if l%2=0 then ⟨Int.add z.val 1,Int.add z.rad 1⟩ else ⟨Int.neg z.val,z.rad⟩
theorem lCe(a:At)(l:ℕ):lC a l=litCode a l:=by
 unfold lC litCode
 rw[FastSumHigh73.encode_eq]
 dsimp only
 split_ifs<;>simp[inc,mul,atom,FastSumHigh73.hadd,FastSumHigh73.hneg]
theorem lCr(a:At)(l:ℕ):0<=(litCode a l).rad:=by
 have:=FastSumHigh73.rad_nonneg (a.get (l/2))
 unfold litCode
 dsimp only
 split_ifs<;>simp[inc,mul,atom]<;>omega
theorem lNe(a:At)(l:ℕ):FastSumHigh73.toCode (FastSumHigh73.ofCode (lC a l))=litCode a l:=by
 rw[lCe]
 have h:=lCr a l
 generalize litCode a l=c at h
 cases c
 simp only[FastSumHigh73.toCode,FastSumHigh73.ofCode]
 congr 1
 ·exact Int.toNat_sub_toNat_neg _
 ·exact Int.toNat_of_nonneg h
def aN(a:At)(k n q w:ℕ):FastSumHigh73.Acc:=
 Nat.rec (motive:=fun _=>ℕ→ℕ->FastSumHigh73.Acc) (fun _ _=>⟨0,0,0⟩) (fun _ ih q w=>fc (Nat.mod q 1024) fun l=>FastSumHigh73.addN (ih (Nat.div q 1024) (Nat.div w k)) (Nat.mod w k) (FastSumHigh73.ofCode (lC a l))) n q w
theorem aNe(a:At)(k n q w:ℕ):FastSumHigh73.toCode (aN a k n q w)=addUp a k n q w:=by
 induction n generalizing q w with
 |zero=>simp[aN,addUp,FastSumHigh73.toCode,atom]
 |succ n ih=>
  show FastSumHigh73.toCode (fc (q%1024) fun l=>FastSumHigh73.addN (aN a k n (q/1024) (w/k)) (w%k) (FastSumHigh73.ofCode (lC a l)))=_
  rw[fce,FastSumHigh73.addN_eq,ih,lNe]
  rfl
def lgT:ℕ:=Nat.rec 0 (fun i s=>Nat.lor s (Nat.shiftLeft i (Nat.mul 10 (Nat.mod (Nat.pow 2 i) 1061)))) 1024
def lg(d:ℕ):ℕ:=Nat.land (Nat.shiftRight lgT (Nat.mul 10 (Nat.mod d 1061))) 1023
def mF(n q:ℕ):ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0) (fun _ ih q=>Nat.lor (Nat.pow 2 (Nat.mod q 1024)) (ih (Nat.div q 1024))) n q
theorem mFe(n q:ℕ):mF n q=mask n q:=by
 induction n generalizing q with
 |zero=>rfl
 |succ n ih=>exact congrArg (Nat.lor _) (ih _)
def rF(db:DB)(top:ℕ):ℕ→ℕ→ℕ->Bool
 | 0,_,_=>false
 | n+1,r,m=>fc (r%65536) fun j=>
  let t:=mF (db.get j%256) (db.get j/256)
  let d:=t^^^(t&&&m)
  decide (j<top)&&(d==0||fc (lg d) fun i=>(d==2^i&&rF db top n (r/65536) (m|||2^(inv i))))
theorem rFe(db:DB)(top n r m:ℕ)(h:rF db top n r m=true):resolve db top n r m=true:=by
 induction n generalizing r m with
 |zero=>exact h
 |succ n ih=>
  simp only[rF,fce,mFe,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  simp only[resolve,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq]
  obtain⟨h1,h2|⟨e,c⟩⟩:=h
  ·exact⟨h1,Or.inl h2⟩
  ·refine⟨h1,Or.inr ?_⟩
   generalize lg _=i at e c
   rw[e,Nat.log2_two_pow]
   exact⟨rfl,ih _ _ c⟩
def cF(a:At)(db wt:DB)(nu nt j:ℕ):Bool:=
 fc j fun j=>
 if j<nt then FastSumHigh73.overN (aN a (2^(wt.get j%128)) (db.get j%256) (db.get j/256) (wt.get j/128))
 else decide (nu<=j)&&rF db j (wt.get j%4096) (wt.get j/4096) (mF (db.get j%256) (db.get j/256)|||units db nu)
def kF(a:At)(db wt:DB)(nu nt st:ℕ):ℕ->Bool
 | 0=>true
 | n+1=>cF a db wt nu nt (st+n)&&kF a db wt nu nt st n
theorem cS{a:At}{db wt:DB}{nu nt st n:ℕ}(h:kF a db wt nu nt st n=true):chunk a db wt nu nt st n=true:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
  simp only[kF,Bool.and_eq_true] at h
  simp only[chunk,Bool.and_eq_true]
  refine⟨ih h.2,?_⟩
  have g:=h.1
  simp only[cF,fce,mFe] at g
  unfold checkAt thCheck rpCheck
  split_ifs at g ⊢
  ·rw[<-aNe]
   exact FastSumHigh73.overN_sound _ g
  ·simp only[Bool.and_eq_true] at g ⊢
   exact⟨g.1,rFe _ _ _ _ _ g.2⟩
theorem sp{a:At}{db wt:DB}{nu nt st:ℕ}(n:ℕ):∀ m,kF a db wt nu nt st (n+m)=true->kF a db wt nu nt st n=true/\kF a db wt nu nt (st+n) m=true
 | 0,h=>⟨h,rfl⟩
 | m+1,h=>by
  have h:(cF a db wt nu nt (st+(n+m))&&kF a db wt nu nt st (n+m))=true:=h
  rw[Bool.and_eq_true] at h
  have g:=sp n m h.2
  refine⟨g.1,?_⟩
  show (cF a db wt nu nt (st+n+m)&&kF a db wt nu nt (st+n) m)=true
  rw[Bool.and_eq_true,Nat.add_assoc]
  exact⟨h.1,g.2⟩
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev a:=Expr.add
private abbrev k:=Expr.num
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev M0 (coeff:Int) (j:Nat):=m coeff (v j)
private abbrev M (coeff:Int) (j:Nat) (tail:Expr):=a (M0 coeff j) tail
private abbrev V (j:Nat) (tail:Expr):=a (v j) tail
private abbrev C (coeff:Int) (tail:Expr):=a (k coeff) tail
private abbrev G (j:Nat):=M0 (-1) j
private abbrev N (j:Nat) (tail:Expr):=a (G j) tail
private abbrev T (j:Nat) (tail:Expr):=M 2 j tail
private abbrev N2 (j:Nat) (tail:Expr):=M (-2) j tail
private def p77Fc {α :Type} (x :ℕ) (f :ℕ->α) :α :=
 Nat.casesOn x (f 0) (fun n=>f (Nat.succ n))
private theorem p77Fce {α :Type} (x :ℕ) (f :ℕ->α):p77Fc x f=f x:=by
 cases x<;>rfl
private theorem p77Shr1 (x :ℕ):Nat.shiftRight x 1=x/2:=by
 change x >>> 1=x/2^1;exact Nat.shiftRight_eq_div_pow x 1
private def p77M60 :ℕ:=1152921504606846975
private def p77M80 :ℕ:=1208925819614629174706175
private def p77Lg60T :ℕ:=0x218868f01f892dc5a234e5595fbabc9d6c0240d52e8b58e980805bf7b19cd47aa70001128d004d984e9ed03035e83c29c1000
private def p77Lg80T :ℕ:=0xa551f571103158562c1429193a5a3cb068c9e113443528b66d5dcf5cdc84c2ef439a8e0141e86c0a4046e47054c4860a6939b4b786401d5efdc0422266ca3071f031124d829004000
private def p77Lg60 (lb :ℕ) :ℕ:=Nat.land (Nat.shiftRight p77Lg60T (Nat.mul 6 (Nat.mod lb 67))) 63
private def p77Lg80 (lb :ℕ) :ℕ:=Nat.land (Nat.shiftRight p77Lg80T (Nat.mul 7 (Nat.mod lb 83))) 127
private def p77PickU (litBits :ℕ) :ℕ->ℕ->ℕ->ℕ->DB
 | 0,_,_,data=>l (1 + ((data % (1 <<< litBits)) <<< 8))
 | d + 1,st,w,data =>
  if w<=1 then l (1 + ((data % (1 <<< litBits)) <<< 8))
  else
   let lf:=w/2
   b (st + lf)
    (p77PickU litBits d st lf data)
    (p77PickU litBits d (st + lf) (w-lf) (data >>> (litBits * lf)))
private def p77Pick {α :Type} (g:RArray α) (idxBits :ℕ) :ℕ->ℕ->ℕ->ℕ->RArray α
 | 0,_,_,data => .leaf (g.get (data % (1 <<< idxBits)))
 | d + 1,st,w,data =>
  if w<=1 then .leaf (g.get (data % (1 <<< idxBits)))
  else
   let lf:=w/2
   .branch (st + lf)
    (p77Pick g idxBits d st lf data)
    (p77Pick g idxBits d (st + lf) (w-lf) (data >>> (idxBits * lf)))
private def p77PickHot (valBits :ℕ) :ℕ->ℕ->ℕ->ℕ->DB
 | 0,_,_,data=>l (data % (1 <<< valBits))
 | d + 1,st,w,data =>
  if w<=1 then l (data % (1 <<< valBits))
  else
   let lf:=w/2
   b (st + lf)
    (p77PickHot valBits d st lf data)
    (p77PickHot valBits d (st + lf) (w-lf) (data >>> (valBits * lf)))
private def p77MapMask:DB->DB
 | .leaf q => .leaf (mF (Nat.mod q 256) (Nat.div q 256))
 | .branch m l r => .branch m (p77MapMask l) (p77MapMask r)
private theorem p77MapMask_get (d:DB) (i :ℕ) :
  (p77MapMask d).get i=mF (Nat.mod (d.get i) 256) (Nat.div (d.get i) 256):=by
 induction d with
 | leaf q=>simp [p77MapMask,RArray.get_eq_getImpl,RArray.getImpl]
 | branch m l r ihl ihr =>
  simp only [p77MapMask,RArray.get_eq_getImpl,RArray.getImpl]
  split<;>simp only [<- RArray.get_eq_getImpl,ihl,ihr]
private theorem p77Branch_left {α :Type} (ns :ℕ) (l r:RArray α) (i :ℕ) (h:i < ns) :
  (RArray.branch ns l r).get i=l.get i:=by
 simp only [RArray.get_eq_getImpl,RArray.getImpl,h, ↓reduceIte]
private def p77Pair:List (ℕ×DB)->List (ℕ×DB)
 | (e0,t0) ::(e1,t1) ::rest=>(e1, .branch e0 t0 t1) ::p77Pair rest
 | xs=>xs
private def p77Merge5 (xs:List (ℕ×DB)):DB :=
 match p77Pair (p77Pair (p77Pair (p77Pair (p77Pair xs)))) with
 | (_,t) ::_=>t
 | [] => .leaf 0
private def p77RevLeaves (rev:List ℕ) (endIdx :ℕ) (acc:List (ℕ×DB)):List (ℕ×DB) :=
 List.rec (motive:=fun _=>ℕ->List (ℕ×DB)->List (ℕ×DB))
  (fun _ acc=>acc)
  (fun mk _ ih e acc=>p77Fc (Nat.sub e 1) fun e'=>ih e' ((e, .leaf mk) ::acc))
  rev endIdx acc
private def p77DecGaps (w mask lb lMask c cur mk s :ℕ) :ℕ×ℕ :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ×ℕ)
    (fun _ mk s=>(mk,s))
    (fun _ ih cur mk s =>
      p77Fc (Nat.land s mask) fun g =>
      p77Fc (Nat.shiftRight s w) fun s1 =>
      match Nat.beq g mask with
      | false =>
        p77Fc (Nat.add cur g) fun lit =>
          ih (Nat.add lit 1) (Nat.lor mk (Nat.shiftLeft 1 lit)) s1
      | true =>
        p77Fc (Nat.add cur (Nat.land s1 lMask)) fun lit =>
        p77Fc (Nat.shiftRight s1 lb) fun s2 =>
          ih (Nat.add lit 1) (Nat.lor mk (Nat.shiftLeft 1 lit)) s2)
    c cur mk s
private def p77DecGapsPure (w mask c cur mk s :ℕ) :ℕ×ℕ :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ×ℕ)
    (fun _ mk s=>(mk,s))
    (fun _ ih cur mk s =>
      p77Fc (Nat.add cur (Nat.land s mask)) fun lit =>
      p77Fc (Nat.shiftRight s w) fun s1 =>
        ih (Nat.add lit 1) (Nat.lor mk (Nat.shiftLeft 1 lit)) s1)
    c cur mk s
private def p77DecMask (lb lMask s :ℕ) :ℕ×ℕ :=
 p77Fc (Nat.land s 15) fun w =>
 p77Fc (Nat.shiftRight s 4) fun s1 =>
 match Nat.beq w 0 with
 | true=>(0,s1)
 | false =>
  p77Fc (Nat.land s1 63) fun c0 =>
  p77Fc (Nat.shiftRight s1 6) fun s2 =>
  match Nat.beq c0 63 with
  | true =>
   p77Fc (Nat.land s2 1023) fun c =>
   p77Fc (Nat.shiftRight s2 10) fun s3 =>
   match Nat.beq w lb with
   | true=>p77DecGapsPure lb lMask c 0 0 s3
   | false=>p77Fc (Nat.sub (Nat.shiftLeft 1 w) 1) fun mask=>p77DecGaps w mask lb lMask c 0 0 s3
  | false =>
   match Nat.beq w lb with
   | true=>p77DecGapsPure lb lMask c0 0 0 s2
   | false=>p77Fc (Nat.sub (Nat.shiftLeft 1 w) 1) fun mask=>p77DecGaps w mask lb lMask c0 0 0 s2
private def p77GetRev (xs:List ℕ) (d :ℕ) :ℕ :=
 Nat.rec (motive:=fun _=>List ℕ->ℕ)
  (fun l=>match l with | x ::_=>x | []=>0)
  (fun _ ih l=>match l with | _ ::t=>ih t | []=>0)
  d xs
private def p77DecCl32Aux (lb lMask len s :ℕ):List ℕ :=
  Nat.rec (motive:=fun _=>List ℕ->ℕ->List ℕ)
    (fun rev _=>rev)
    (fun _ ih rev s =>
      match Nat.beq (Nat.land s 1) 0 with
      | true =>
        match p77DecMask lb lMask (Nat.shiftRight s 1) with
        | (mk,s')=>p77Fc mk fun mk=>p77Fc s' fun s'=>ih (mk ::rev) s'
      | false =>
        p77Fc (Nat.land (Nat.shiftRight s 1) 31) fun d =>
        match p77DecMask lb lMask (Nat.shiftRight s 6) with
        | (xm,s') =>
          p77Fc (Nat.xor (p77GetRev rev d) xm) fun mk =>
          p77Fc s' fun s'=>ih (mk ::rev) s')
    len [] s
private def p77Cl32 (lb lMask st w data :ℕ):DB :=
 p77Merge5 (p77RevLeaves (p77DecCl32Aux lb lMask w data) (Nat.add st w) [])
private def p77DecRp32Aux (lenBits lMask w lengths data :ℕ):List ℕ :=
  Nat.rec (motive:=fun _=>List ℕ->ℕ->ℕ->List ℕ)
    (fun rev _ _=>rev)
    (fun _ ih rev ls ds =>
      p77Fc (Nat.land ls lMask) fun bl =>
      p77Fc (Nat.land ds (Nat.sub (Nat.shiftLeft 1 bl) 1)) fun rec =>
      p77Fc (Nat.shiftRight ls lenBits) fun ls' =>
      p77Fc (Nat.shiftRight ds bl) fun ds' =>
        ih (rec ::rev) ls' ds')
    w [] lengths data
private def p77Rp32 (lenBits st w lengths data :ℕ):DB :=
 p77Merge5 (p77RevLeaves (p77DecRp32Aux lenBits (Nat.sub (Nat.shiftLeft 1 lenBits) 1) w lengths data) (Nat.add st w) [])
private structure P77Enc where
 p :ℕ
 n :ℕ
 r :ℕ
 supp :ℕ
 deg :ℕ
private def P77Enc.toAcc (x:P77Enc):FastSumHigh73.Acc:=⟨x.p,x.n,x.r⟩
private structure P77PA where
 p :ℕ
 n :ℕ
 r :ℕ
 p1 :ℕ
 r1 :ℕ
 supp :ℕ
 deg :ℕ
private structure P77Row where
 p :ℕ
 n :ℕ
 r :ℕ
 supp :ℕ
 deg :ℕ
private def P77Row.toAcc (x:P77Row):FastSumHigh73.Acc:=⟨x.p,x.n,x.r⟩
private def p77FcPA {α :Type} (x:P77PA) (f:P77PA->α) :α :=
 match x with
 | ⟨p,n,r,p1,r1,su,dg⟩ =>
  p77Fc p fun p=>p77Fc n fun n=>p77Fc r fun r =>
  p77Fc p1 fun p1=>p77Fc r1 fun r1 =>
  p77Fc su fun su=>p77Fc dg fun dg=>f ⟨p,n,r,p1,r1,su,dg⟩
private theorem p77FcPA_eq {α :Type} (x:P77PA) (f:P77PA->α) :
  p77FcPA x f=f x:=by
 cases x;simp [p77FcPA,p77Fce]
private def p77EncPA:Expr->P77Enc
 | .num k =>
  match k with
  | .ofNat u=>⟨u,0,u,0,0⟩
  | .negSucc u=>⟨0,Nat.add u 1,Nat.add u 1,0,0⟩
 | .var i=>⟨Nat.shiftLeft 1 (Nat.mul 80 (Nat.add i 1)),0,1,Nat.shiftLeft 1 i,1⟩
 | .add a b =>
  match p77EncPA a,p77EncPA b with
  | ⟨ap,an,ar,asu,adg⟩,⟨bp,bn,br,bsu,bdg⟩ =>
   ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br,Nat.lor asu bsu,Nat.add adg bdg⟩
 | .sub a b =>
  match p77EncPA a,p77EncPA b with
  | ⟨ap,an,ar,asu,adg⟩,⟨bp,bn,br,bsu,bdg⟩ =>
   ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br,Nat.lor asu bsu,Nat.add adg bdg⟩
 | .neg a =>
  match p77EncPA a with
  | ⟨ap,an,ar,asu,adg⟩ => ⟨an,ap,ar,asu,adg⟩
 | .mulL k a | .mulR a k =>
  match p77EncPA a with
  | ⟨ap,an,ar,asu,adg⟩ =>
   match k with
   | .ofNat u =>
    match Nat.beq u 0 with
    | true=>⟨0,0,0,0,0⟩
    | false=>⟨Nat.mul u ap,Nat.mul u an,Nat.mul u ar,asu,adg⟩
   | .negSucc u =>
    let m:=Nat.add u 1
    ⟨Nat.mul m an,Nat.mul m ap,Nat.mul m ar,asu,adg⟩
private def p77ToPA (x:P77Enc):P77PA :=
 match x with
 | ⟨p,n,r,su,dg⟩ => ⟨p,n,r,Nat.add p 1,Nat.add r 1,su,dg⟩
private theorem p77EncPA_eq (e:Expr) :
  FastSumHigh73.toCode (p77EncPA e).toAcc=FastSumHigh73.encode e:=by
 induction e with
 | num k =>
  cases k with
  | ofNat u=>simp [p77EncPA,P77Enc.toAcc,FastSumHigh73.toCode,FastSumHigh73.encode,FastSumHigh73.iabs]
  | negSucc u =>
   simp only [p77EncPA,P77Enc.toAcc,FastSumHigh73.toCode,FastSumHigh73.encode,FastSumHigh73.iabs,Nat.add_eq]
   congr 1
 | var i =>
  simp [p77EncPA,P77Enc.toAcc,FastSumHigh73.toCode,FastSumHigh73.encode]
 | add a b iha ihb =>
  simp only [p77EncPA,FastSumHigh73.encode,FastSumHigh73.hadd] at iha ihb ⊢
  cases ha:p77EncPA a;cases hb:p77EncPA b
  rw [ha] at iha;rw [hb] at ihb
  simp only [P77Enc.toAcc,FastSumHigh73.toCode,Nat.add_eq] at iha ihb ⊢
  have h1:=congrArg Code.val iha;have h2:=congrArg Code.val ihb
  have r1:=congrArg Code.rad iha;have r2:=congrArg Code.rad ihb
  dsimp only at h1 h2 r1 r2
  congr 1
  ·rw [<- h1, <- h2];push_cast;ring
  ·rw [<- r1, <- r2];push_cast;ring
 | sub a b iha ihb =>
  simp only [p77EncPA,FastSumHigh73.encode,FastSumHigh73.hsub,FastSumHigh73.hadd] at iha ihb ⊢
  cases ha:p77EncPA a;cases hb:p77EncPA b
  rw [ha] at iha;rw [hb] at ihb
  simp only [P77Enc.toAcc,FastSumHigh73.toCode,Nat.add_eq] at iha ihb ⊢
  have h1:=congrArg Code.val iha;have h2:=congrArg Code.val ihb
  have r1:=congrArg Code.rad iha;have r2:=congrArg Code.rad ihb
  dsimp only at h1 h2 r1 r2
  congr 1
  ·rw [<- h1, <- h2];push_cast;ring
  ·rw [<- r1, <- r2];push_cast;ring
 | neg a ih =>
  simp only [p77EncPA,FastSumHigh73.encode,FastSumHigh73.hneg] at ih ⊢
  cases ha:p77EncPA a;rw [ha] at ih
  simp only [P77Enc.toAcc,FastSumHigh73.toCode] at ih ⊢
  have h1:=congrArg Code.val ih;have r1:=congrArg Code.rad ih
  dsimp only at h1 r1
  congr 1
  ·rw [<- h1];ring
 | mulL k a ih =>
  simp only [p77EncPA,FastSumHigh73.encode,FastSumHigh73.hmul] at ih ⊢
  cases ha:p77EncPA a;rw [ha] at ih
  simp only [P77Enc.toAcc,FastSumHigh73.toCode] at ih ⊢
  have h1:=congrArg Code.val ih;have r1:=congrArg Code.rad ih
  dsimp only at h1 r1
  cases k with
  | ofNat u =>
   dsimp only
   cases h0:Nat.beq u 0 with
   | true =>
    dsimp only
    have hu:u=0:=Nat.eq_of_beq_eq_true h0
    subst hu;simp [FastSumHigh73.iabs, <- h1, <- r1]
   | false =>
    dsimp only
    simp only [FastSumHigh73.iabs,Int.ofNat_eq_coe,Nat.mul_eq, <- h1, <- r1]
    congr 1<;>(push_cast;ring)
  | negSucc u =>
   simp only [FastSumHigh73.iabs,Int.ofNat_eq_coe,Nat.add_eq,Nat.mul_eq, <- h1, <- r1]
   congr 1
   ·rw [Int.negSucc_eq];push_cast;ring
 | mulR a k ih =>
  simp only [p77EncPA,FastSumHigh73.encode,FastSumHigh73.hmul] at ih ⊢
  cases ha:p77EncPA a;rw [ha] at ih
  simp only [P77Enc.toAcc,FastSumHigh73.toCode] at ih ⊢
  have h1:=congrArg Code.val ih;have r1:=congrArg Code.rad ih
  dsimp only at h1 r1
  cases k with
  | ofNat u =>
   dsimp only
   cases h0:Nat.beq u 0 with
   | true =>
    dsimp only
    have hu:u=0:=Nat.eq_of_beq_eq_true h0
    subst hu;simp [FastSumHigh73.iabs, <- h1, <- r1]
   | false =>
    dsimp only
    simp only [FastSumHigh73.iabs,Int.ofNat_eq_coe,Nat.mul_eq, <- h1, <- r1]
    congr 1<;>(push_cast;ring)
  | negSucc u =>
   simp only [FastSumHigh73.iabs,Int.ofNat_eq_coe,Nat.add_eq,Nat.mul_eq, <- h1, <- r1]
   congr 1
   ·rw [Int.negSucc_eq];push_cast;ring
private def p77MapAt:At->RArray P77PA
 | .leaf e=>p77FcPA (p77ToPA (p77EncPA e)) RArray.leaf
 | .branch m l r => .branch m (p77MapAt l) (p77MapAt r)
private theorem p77MapAt_get (a:At) (i :ℕ):(p77MapAt a).get i=p77ToPA (p77EncPA (a.get i)):=by
 induction a with
 | leaf e=>simp [p77MapAt,p77FcPA_eq,RArray.get_eq_getImpl,RArray.getImpl]
 | branch m l r ihl ihr =>
  simp only [p77MapAt,RArray.get_eq_getImpl,RArray.getImpl]
  split<;>simp only [<- RArray.get_eq_getImpl,ihl,ihr]
private theorem p77MapAt_pick (ga:At) (ib :ℕ) : ∀ d st w data,
  p77MapAt (p77Pick ga ib d st w data)=p77Pick (p77MapAt ga) ib d st w data:=by
 intro d
 induction d with
 | zero =>
  intro st w data
  simp [p77Pick,p77MapAt,p77FcPA_eq,p77MapAt_get]
 | succ k ih =>
  intro st w data
  unfold p77Pick
  split_ifs
  ·simp [p77MapAt,p77FcPA_eq,p77MapAt_get]
  ·simp only [p77MapAt,ih]
private theorem p77LitPos_ok {c:Context} {a:At} {l :ℕ}
  (hl : ¬sign c a l) (he:Nat.beq (Nat.land l 1) 0=true) :
  let x:=(p77MapAt a).get (Nat.shiftRight l 1)
  Can c (FastSumHigh73.toCode ⟨x.p1,x.n,x.r1⟩):=by
 simp only [p77Shr1,p77MapAt_get,p77ToPA]
 have hg:=p77EncPA_eq (a.get (l/2))
 have hb:=badlit hl
 rw [<- lCe] at hb
 unfold lC at hb;dsimp only at hb
 have hm:l % 2=0:=by
  have h1:l &&& 1=0:=Nat.eq_of_beq_eq_true he
  rwa [Nat.and_one_is_mod] at h1
 rw [if_pos hm] at hb
 cases ha:p77EncPA (a.get (l/2)) with
 | mk pp nn rr su dg =>
  rw [ha] at hg;dsimp only
  have hEq:FastSumHigh73.toCode ⟨Nat.add pp 1,nn,Nat.add rr 1⟩ =
    ⟨Int.add (FastSumHigh73.encode (a.get (l/2))).val 1,
     Int.add (FastSumHigh73.encode (a.get (l/2))).rad 1⟩ := by
   rw [<- hg];simp only [FastSumHigh73.toCode,P77Enc.toAcc,FastSumHigh73.hadd,Nat.add_eq]
   congr 1<;>(push_cast;ring)
  simpa only [hEq] using hb
private theorem p77LitNeg_ok {c:Context} {a:At} {l :ℕ}
  (hl : ¬sign c a l) (he:Nat.beq (Nat.land l 1) 0=false) :
  let x:=(p77MapAt a).get (Nat.shiftRight l 1)
  Can c (FastSumHigh73.toCode ⟨x.n,x.p,x.r⟩):=by
 simp only [p77Shr1,p77MapAt_get,p77ToPA]
 have hg:=p77EncPA_eq (a.get (l/2))
 have hb:=badlit hl
 rw [<- lCe] at hb
 unfold lC at hb;dsimp only at hb
 have hm : ¬(l % 2=0):=fun h=>by
  have h1:Nat.land l 1=0:=by change l &&& 1=0;rw [Nat.and_one_is_mod,h]
  rw [h1] at he;cases he
 rw [if_neg hm] at hb
 cases ha:p77EncPA (a.get (l/2)) with
 | mk pp nn rr su dg =>
  rw [ha] at hg;dsimp only
  have hEq:FastSumHigh73.toCode ⟨nn,pp,rr⟩ =
    ⟨Int.neg (FastSumHigh73.encode (a.get (l/2))).val,
     (FastSumHigh73.encode (a.get (l/2))).rad⟩ := by
   rw [<- hg];simp only [FastSumHigh73.toCode,P77Enc.toAcc,FastSumHigh73.hneg]
   congr 1;ring
  simpa only [hEq] using hb
private theorem p77Add1_ok {c:Context} {ap an ar lp ln lr :ℕ}
  (ha:Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩))
  (hl:Can c (FastSumHigh73.toCode ⟨lp,ln,lr⟩)) :
  Can c (FastSumHigh73.toCode ⟨Nat.add ap lp,Nat.add an ln,Nat.add ar lr⟩):=by
 have h:(⟨Nat.add ap lp,Nat.add an ln,Nat.add ar lr⟩ :FastSumHigh73.Acc) =
   FastSumHigh73.addN ⟨ap,an,ar⟩ 1 ⟨lp,ln,lr⟩ := by
  simp [FastSumHigh73.addN,Nat.mul_eq]
 rw [h,FastSumHigh73.addN_eq]
 exact combine 1 hl ha
private theorem p77AddW_ok {c:Context} {ap an ar lp ln lr :ℕ} (w :ℕ)
  (ha:Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩))
  (hl:Can c (FastSumHigh73.toCode ⟨lp,ln,lr⟩)) :
  Can c (FastSumHigh73.toCode ⟨Nat.add ap (Nat.mul w lp),Nat.add an (Nat.mul w ln),Nat.add ar (Nat.mul w lr)⟩):=by
 change Can c (FastSumHigh73.toCode (FastSumHigh73.addN ⟨ap,an,ar⟩ w ⟨lp,ln,lr⟩))
 rw [FastSumHigh73.addN_eq]
 exact combine w hl ha
private def p77SatM (c:Context) (a:At) (m :ℕ):Prop :=
 ∃ i,m.testBit i=true/\sign c a i
private theorem p77WordBit_ok (orig base b :ℕ)
  (htb:Nat.beq (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight orig base) p77M60) b) 1) 1=true) :
  orig.testBit (Nat.add base b)=true:=by
 have heq:(((orig >>> base) &&& (2^60-1)) >>> b) &&& 1=1:=Nat.eq_of_beq_eq_true htb
 have h1:((orig >>> base) &&& (2^60-1)).testBit b=true:=by
  simp only [Nat.testBit];rw [Nat.and_comm,heq];rfl
 rw [Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,Bool.and_eq_true,Nat.testBit_shiftRight] at h1
 exact h1.2
private def p77WordDir1 (pa:RArray P77PA) (wOrig base fuel w ap an ar :ℕ) :ℕ×ℕ×ℕ :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->ℕ×ℕ×ℕ)
    (fun _ ap an ar=>(ap,an,ar))
    (fun _ ih w ap an ar =>
      match Nat.beq w 0 with
      | true=>(ap,an,ar)
      | false =>
        p77Fc (Nat.xor w (Nat.land w (Nat.sub w 1))) fun lb =>
        p77Fc (p77Lg60 lb) fun b =>
        match Nat.beq (Nat.land (Nat.shiftRight wOrig b) 1) 1 with
        | false=>(ap,an,ar)
        | true =>
          p77Fc (Nat.add base b) fun l =>
          match pa.get (Nat.shiftRight l 1) with
          | ⟨p,n,r,p1,r1,_,_⟩ =>
            match Nat.beq (Nat.land l 1) 0 with
            | true=>ih (Nat.xor w lb) (Nat.add ap p1) (Nat.add an n) (Nat.add ar r1)
            | false=>ih (Nat.xor w lb) (Nat.add ap n) (Nat.add an p) (Nat.add ar r))
    fuel w ap an ar
private theorem p77WordDir1_ok {c:Context} {a:At} {orig base :ℕ}
    (h : ¬p77SatM c a orig) :
    ∀ fuel w ap an ar ap' an' ar',
      Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩) ->
      p77WordDir1 (p77MapAt a) (Nat.land (Nat.shiftRight orig base) p77M60) base fuel w ap an ar=(ap',an',ar') ->
      Can c (FastSumHigh73.toCode ⟨ap',an',ar'⟩):=by
  intro fuel
  induction fuel with
  | zero=>intro _ _ _ _ _ _ _ hacc heq;cases heq;exact hacc
  | succ f ih =>
    intro w ap an ar ap' an' ar' hacc heq
    unfold p77WordDir1 at heq;dsimp only at heq
    cases h0:Nat.beq w 0 with
    | true=>rw [h0] at heq;cases heq;exact hacc
    | false =>
      rw [h0] at heq;dsimp only at heq;rw [p77Fce,p77Fce] at heq
      cases hchk:Nat.beq (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight orig base) p77M60)
          (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))) 1) 1 with
      | false=>rw [hchk] at heq;cases heq;exact hacc
      | true =>
        rw [hchk] at heq;dsimp only at heq;rw [p77Fce] at heq
        have hbit:=p77WordBit_ok orig base _ hchk
        have hnl : ¬sign c a (Nat.add base (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))) :=
          fun hs=>h ⟨_,hbit,hs⟩
        generalize hl:Nat.add base (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))=l at hnl heq
        cases he:Nat.beq (Nat.land l 1) 0 with
        | true =>
          rw [he] at heq
          exact ih _ _ _ _ ap' an' ar' (p77Add1_ok hacc (p77LitPos_ok hnl he)) heq
        | false =>
          rw [he] at heq
          exact ih _ _ _ _ ap' an' ar' (p77Add1_ok hacc (p77LitNeg_ok hnl he)) heq
private def p77MaskDir1 (pa:RArray P77PA) (fuel base mk ap an ar :ℕ) :ℕ×ℕ×ℕ :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->ℕ->ℕ×ℕ×ℕ)
    (fun _ _ ap an ar=>(ap,an,ar))
    (fun _ ih base mk ap an ar =>
      match Nat.beq mk 0 with
      | true=>(ap,an,ar)
      | false =>
        p77Fc (Nat.land mk p77M60) fun w =>
        match Nat.beq w 0 with
        | true=>ih (Nat.add base 60) (Nat.shiftRight mk 60) ap an ar
        | false =>
          match p77WordDir1 pa w base 60 w ap an ar with
          | (ap1,an1,ar1)=>ih (Nat.add base 60) (Nat.shiftRight mk 60) ap1 an1 ar1)
    fuel base mk ap an ar
private theorem p77MaskDir1_ok {c:Context} {a:At} {orig :ℕ}
  (h : ¬p77SatM c a orig) :
  ∀ fuel base ap an ar ap' an' ar',
   Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩) ->
   p77MaskDir1 (p77MapAt a) fuel base (Nat.shiftRight orig base) ap an ar=(ap',an',ar') ->
   Can c (FastSumHigh73.toCode ⟨ap',an',ar'⟩):=by
 intro fuel
 induction fuel with
 | zero=>intro _ _ _ _ _ _ _ hacc heq;cases heq;exact hacc
 | succ f ih =>
  intro base ap an ar ap' an' ar' hacc heq
  unfold p77MaskDir1 at heq;dsimp only at heq
  cases h0:Nat.beq (Nat.shiftRight orig base) 0 with
  | true=>rw [h0] at heq;cases heq;exact hacc
  | false =>
   rw [h0] at heq;dsimp only at heq;rw [p77Fce] at heq
   have hsh:Nat.shiftRight (Nat.shiftRight orig base) 60=Nat.shiftRight orig (Nat.add base 60):=by
    change (orig >>> base) >>> 60=orig >>> (base + 60);rw [Nat.shiftRight_add]
   rw [hsh] at heq
   cases hw:Nat.beq (Nat.land (Nat.shiftRight orig base) p77M60) 0 with
   | true=>rw [hw] at heq;dsimp only at heq;exact ih (Nat.add base 60) ap an ar ap' an' ar' hacc heq
   | false =>
    rw [hw] at heq;dsimp only at heq
    cases hwd:p77WordDir1 (p77MapAt a) (Nat.land (Nat.shiftRight orig base) p77M60) base 60
      (Nat.land (Nat.shiftRight orig base) p77M60) ap an ar with
    | mk ap1 p1 =>
     rcases p1 with ⟨an1,ar1⟩
     rw [hwd] at heq;dsimp only at heq
     exact ih (Nat.add base 60) ap1 an1 ar1 ap' an' ar' (p77WordDir1_ok h 60 _ _ _ _ _ _ _ hacc hwd) heq
private def p77WordDir (pa:RArray P77PA) (bw wMask wOrig base fuel w ap an ar s :ℕ) :
    ℕ×ℕ×ℕ×ℕ :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->ℕ->ℕ×ℕ×ℕ×ℕ)
    (fun _ ap an ar s=>(ap,an,ar,s))
    (fun _ ih w ap an ar s =>
      match Nat.beq w 0 with
      | true=>(ap,an,ar,s)
      | false =>
        p77Fc (Nat.xor w (Nat.land w (Nat.sub w 1))) fun lb =>
        p77Fc (p77Lg60 lb) fun b =>
        match Nat.beq (Nat.land (Nat.shiftRight wOrig b) 1) 1 with
        | false=>(ap,an,ar,s)
        | true =>
          p77Fc (Nat.add base b) fun l =>
          p77Fc (Nat.land s wMask) fun wm =>
          match pa.get (Nat.shiftRight l 1) with
          | ⟨p,n,r,p1,r1,_,_⟩ =>
            match Nat.beq wm 0 with
            | true =>
              match Nat.beq (Nat.land l 1) 0 with
              | true=>ih (Nat.xor w lb) (Nat.add ap p1) (Nat.add an n) (Nat.add ar r1) (Nat.shiftRight s bw)
              | false=>ih (Nat.xor w lb) (Nat.add ap n) (Nat.add an p) (Nat.add ar r) (Nat.shiftRight s bw)
            | false =>
              p77Fc (Nat.add wm 1) fun wt =>
              match Nat.beq (Nat.land l 1) 0 with
              | true=>ih (Nat.xor w lb) (Nat.add ap (Nat.mul wt p1)) (Nat.add an (Nat.mul wt n)) (Nat.add ar (Nat.mul wt r1)) (Nat.shiftRight s bw)
              | false=>ih (Nat.xor w lb) (Nat.add ap (Nat.mul wt n)) (Nat.add an (Nat.mul wt p)) (Nat.add ar (Nat.mul wt r)) (Nat.shiftRight s bw))
    fuel w ap an ar s
private theorem p77WordDir_ok {c:Context} {a:At} {bw wMask orig base :ℕ}
    (h : ¬p77SatM c a orig) :
    ∀ fuel w ap an ar s ap' an' ar' s',
      Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩) ->
      p77WordDir (p77MapAt a) bw wMask (Nat.land (Nat.shiftRight orig base) p77M60) base fuel w ap an ar s=(ap',an',ar',s') ->
      Can c (FastSumHigh73.toCode ⟨ap',an',ar'⟩):=by
  intro fuel
  induction fuel with
  | zero=>intro _ _ _ _ _ _ _ _ _ hacc heq;cases heq;exact hacc
  | succ f ih =>
    intro w ap an ar s ap' an' ar' s' hacc heq
    unfold p77WordDir at heq;dsimp only at heq
    cases h0:Nat.beq w 0 with
    | true=>rw [h0] at heq;cases heq;exact hacc
    | false =>
      rw [h0] at heq;dsimp only at heq;rw [p77Fce,p77Fce] at heq
      cases hchk:Nat.beq (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight orig base) p77M60)
          (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))) 1) 1 with
      | false=>rw [hchk] at heq;cases heq;exact hacc
      | true =>
        rw [hchk] at heq;dsimp only at heq;rw [p77Fce,p77Fce] at heq
        have hbit:=p77WordBit_ok orig base _ hchk
        have hnl : ¬sign c a (Nat.add base (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))) :=
          fun hs=>h ⟨_,hbit,hs⟩
        generalize hl:Nat.add base (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))=l at hnl heq
        cases hwm:Nat.beq (Nat.land s wMask) 0 with
        | true =>
          rw [hwm] at heq;dsimp only at heq
          cases he:Nat.beq (Nat.land l 1) 0 with
          | true =>
            rw [he] at heq
            exact ih _ _ _ _ _ ap' an' ar' s' (p77Add1_ok hacc (p77LitPos_ok hnl he)) heq
          | false =>
            rw [he] at heq
            exact ih _ _ _ _ _ ap' an' ar' s' (p77Add1_ok hacc (p77LitNeg_ok hnl he)) heq
        | false =>
          rw [hwm] at heq;dsimp only at heq;rw [p77Fce] at heq
          cases he:Nat.beq (Nat.land l 1) 0 with
          | true =>
            rw [he] at heq
            exact ih _ _ _ _ _ ap' an' ar' s' (p77AddW_ok _ hacc (p77LitPos_ok hnl he)) heq
          | false =>
            rw [he] at heq
            exact ih _ _ _ _ _ ap' an' ar' s' (p77AddW_ok _ hacc (p77LitNeg_ok hnl he)) heq
private def p77MaskDir (pa:RArray P77PA) (bw wMask fuel base mk ap an ar s :ℕ) :
    ℕ×ℕ×ℕ×ℕ :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ×ℕ×ℕ×ℕ)
    (fun _ _ ap an ar s=>(ap,an,ar,s))
    (fun _ ih base mk ap an ar s =>
      match Nat.beq mk 0 with
      | true=>(ap,an,ar,s)
      | false =>
        p77Fc (Nat.land mk p77M60) fun w =>
        match Nat.beq w 0 with
        | true=>ih (Nat.add base 60) (Nat.shiftRight mk 60) ap an ar s
        | false =>
          match p77WordDir pa bw wMask w base 60 w ap an ar s with
          | (ap1,an1,ar1,s1)=>ih (Nat.add base 60) (Nat.shiftRight mk 60) ap1 an1 ar1 s1)
    fuel base mk ap an ar s
private theorem p77MaskDir_ok {c:Context} {a:At} {bw wMask orig :ℕ}
  (h : ¬p77SatM c a orig) :
  ∀ fuel base ap an ar s ap' an' ar' s',
   Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩) ->
   p77MaskDir (p77MapAt a) bw wMask fuel base (Nat.shiftRight orig base) ap an ar s=(ap',an',ar',s') ->
   Can c (FastSumHigh73.toCode ⟨ap',an',ar'⟩):=by
 intro fuel
 induction fuel with
 | zero=>intro _ _ _ _ _ _ _ _ _ hacc heq;cases heq;exact hacc
 | succ f ih =>
  intro base ap an ar s ap' an' ar' s' hacc heq
  unfold p77MaskDir at heq;dsimp only at heq
  cases h0:Nat.beq (Nat.shiftRight orig base) 0 with
  | true=>rw [h0] at heq;cases heq;exact hacc
  | false =>
   rw [h0] at heq;dsimp only at heq;rw [p77Fce] at heq
   have hsh:Nat.shiftRight (Nat.shiftRight orig base) 60=Nat.shiftRight orig (Nat.add base 60):=by
    change (orig >>> base) >>> 60=orig >>> (base + 60);rw [Nat.shiftRight_add]
   rw [hsh] at heq
   cases hw:Nat.beq (Nat.land (Nat.shiftRight orig base) p77M60) 0 with
   | true=>rw [hw] at heq;dsimp only at heq;exact ih (Nat.add base 60) ap an ar s ap' an' ar' s' hacc heq
   | false =>
    rw [hw] at heq;dsimp only at heq
    cases hwd:p77WordDir (p77MapAt a) bw wMask (Nat.land (Nat.shiftRight orig base) p77M60) base 60
      (Nat.land (Nat.shiftRight orig base) p77M60) ap an ar s with
    | mk ap1 p1 =>
     rcases p1 with ⟨an1,ar1,s1⟩
     rw [hwd] at heq;dsimp only at heq
     exact ih (Nat.add base 60) ap1 an1 ar1 s1 ap' an' ar' s' (p77WordDir_ok h 60 _ _ _ _ _ _ _ _ _ hacc hwd) heq
private def p77WordRows (pa:RArray P77PA) (wOrig base fuel w :ℕ) (acc:List P77Row):List P77Row :=
  Nat.rec (motive:=fun _=>ℕ->List P77Row->List P77Row)
    (fun _ acc=>acc)
    (fun _ ih w acc =>
      match Nat.beq w 0 with
      | true=>acc
      | false =>
        p77Fc (Nat.xor w (Nat.land w (Nat.sub w 1))) fun lb =>
        p77Fc (p77Lg60 lb) fun b =>
        match Nat.beq (Nat.land (Nat.shiftRight wOrig b) 1) 1 with
        | false=>acc
        | true =>
          p77Fc (Nat.add base b) fun l =>
          match pa.get (Nat.shiftRight l 1) with
          | ⟨p,n,r,p1,r1,su,dg⟩ =>
            match Nat.beq (Nat.land l 1) 0 with
            | true=>ih (Nat.xor w lb) (⟨p1,n,r1,su,dg⟩ ::acc)
            | false=>ih (Nat.xor w lb) (⟨n,p,r,su,dg⟩ ::acc))
    fuel w acc
private theorem p77WordRows_ok {c:Context} {a:At} {orig base :ℕ}
    (h : ¬p77SatM c a orig) :
    ∀ fuel w acc,(∀ x∈acc,Can c (FastSumHigh73.toCode x.toAcc)) ->
      ∀ x∈p77WordRows (p77MapAt a) (Nat.land (Nat.shiftRight orig base) p77M60) base fuel w acc,
        Can c (FastSumHigh73.toCode x.toAcc):=by
  intro fuel
  induction fuel with
  | zero=>intro _ _ ha;exact ha
  | succ f ih =>
    intro w acc ha
    unfold p77WordRows;dsimp only
    cases h0:Nat.beq w 0 with
    | true=>exact ha
    | false =>
      dsimp only;rw [p77Fce,p77Fce]
      cases hchk:Nat.beq (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight orig base) p77M60)
          (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))) 1) 1 with
      | false=>exact ha
      | true =>
        dsimp only;rw [p77Fce]
        have hbit:=p77WordBit_ok orig base _ hchk
        have hnl : ¬sign c a (Nat.add base (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))) :=
          fun hs=>h ⟨_,hbit,hs⟩
        generalize hl:Nat.add base (p77Lg60 (Nat.xor w (Nat.land w (Nat.sub w 1))))=l at hnl ⊢
        cases he:Nat.beq (Nat.land l 1) 0 with
        | true =>
          apply ih
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          ·exact p77LitPos_ok hnl he
          ·exact ha x hm
        | false =>
          apply ih
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          ·exact p77LitNeg_ok hnl he
          ·exact ha x hm
private def p77MaskRows (pa:RArray P77PA) (fuel base mk :ℕ) (acc:List P77Row):List P77Row :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->List P77Row->List P77Row)
    (fun _ _ acc=>acc)
    (fun _ ih base mk acc =>
      match Nat.beq mk 0 with
      | true=>acc
      | false =>
        p77Fc (Nat.land mk p77M60) fun w =>
        match Nat.beq w 0 with
        | true=>ih (Nat.add base 60) (Nat.shiftRight mk 60) acc
        | false=>ih (Nat.add base 60) (Nat.shiftRight mk 60) (p77WordRows pa w base 60 w acc))
    fuel base mk acc
private theorem p77MaskRows_ok {c:Context} {a:At} {orig :ℕ}
  (h : ¬p77SatM c a orig) :
  ∀ fuel base acc,(∀ x∈acc,Can c (FastSumHigh73.toCode x.toAcc)) ->
   ∀ x∈p77MaskRows (p77MapAt a) fuel base (Nat.shiftRight orig base) acc,
    Can c (FastSumHigh73.toCode x.toAcc):=by
 intro fuel
 induction fuel with
 | zero=>intro _ _ ha;exact ha
 | succ f ih =>
  intro base acc ha
  unfold p77MaskRows;dsimp only
  cases h0:Nat.beq (Nat.shiftRight orig base) 0 with
  | true=>exact ha
  | false =>
   dsimp only;rw [p77Fce]
   have hsh:Nat.shiftRight (Nat.shiftRight orig base) 60=Nat.shiftRight orig (Nat.add base 60):=by
    change (orig >>> base) >>> 60=orig >>> (base + 60);rw [Nat.shiftRight_add]
   rw [hsh]
   cases hw:Nat.beq (Nat.land (Nat.shiftRight orig base) p77M60) 0 with
   | true=>dsimp only;exact ih (Nat.add base 60) acc ha
   | false=>dsimp only;exact ih (Nat.add base 60) _ (p77WordRows_ok h 60 _ acc ha)
private def p77RVarCPS {β :Type} (s :ℕ) (k :ℕ->ℕ->β) :β :=
  match Nat.beq (Nat.land s 8) 0 with
  | true =>
    p77Fc (Nat.add (Nat.land s 7) 1) fun w =>
    p77Fc (Nat.shiftRight s 4) fun s'=>k w s'
  | false =>
    Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->β)
      (fun acc _ s=>k (Nat.add acc 1) s)
      (fun _ ih acc sh s =>
        p77Fc (Nat.land s 7) fun d =>
        p77Fc (Nat.shiftRight s 4) fun s' =>
        match Nat.beq (Nat.land s 8) 0 with
        | true=>p77Fc (Nat.add (Nat.add acc (Nat.shiftLeft d sh)) 1) fun w=>k w s'
        | false=>p77Fc (Nat.add acc (Nat.shiftLeft d sh)) fun acc'=>ih acc' (Nat.add sh 3) s')
      12 (Nat.land s 7) 3 (Nat.shiftRight s 4)
private def p77RVar (s :ℕ) :ℕ×ℕ:=p77RVarCPS s Prod.mk
private theorem p77RVarCPS_eq {β :Type} (s :ℕ) (k :ℕ->ℕ->β) :
    p77RVarCPS s k=k (p77RVar s).1 (p77RVar s).2:=by
  unfold p77RVar p77RVarCPS
  cases Nat.beq (Nat.land s 8) 0 with
  | true=>simp [p77Fce]
  | false =>
    have hgen : ∀ fuel acc sh st,
        Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->β)
          (fun acc _ st=>k (Nat.add acc 1) st)
          (fun _ ih acc sh st =>
            p77Fc (Nat.land st 7) fun d =>
            p77Fc (Nat.shiftRight st 4) fun s' =>
            match Nat.beq (Nat.land st 8) 0 with
            | true=>p77Fc (Nat.add (Nat.add acc (Nat.shiftLeft d sh)) 1) fun w=>k w s'
            | false=>p77Fc (Nat.add acc (Nat.shiftLeft d sh)) fun acc'=>ih acc' (Nat.add sh 3) s')
          fuel acc sh st =
        k (Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ×ℕ)
          (fun acc _ st=>(Nat.add acc 1,st))
          (fun _ ih acc sh st =>
            p77Fc (Nat.land st 7) fun d =>
            p77Fc (Nat.shiftRight st 4) fun s' =>
            match Nat.beq (Nat.land st 8) 0 with
            | true=>p77Fc (Nat.add (Nat.add acc (Nat.shiftLeft d sh)) 1) fun w=>(w,s')
            | false=>p77Fc (Nat.add acc (Nat.shiftLeft d sh)) fun acc'=>ih acc' (Nat.add sh 3) s')
          fuel acc sh st).1
          (Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ×ℕ)
          (fun acc _ st=>(Nat.add acc 1,st))
          (fun _ ih acc sh st =>
            p77Fc (Nat.land st 7) fun d =>
            p77Fc (Nat.shiftRight st 4) fun s' =>
            match Nat.beq (Nat.land st 8) 0 with
            | true=>p77Fc (Nat.add (Nat.add acc (Nat.shiftLeft d sh)) 1) fun w=>(w,s')
            | false=>p77Fc (Nat.add acc (Nat.shiftLeft d sh)) fun acc'=>ih acc' (Nat.add sh 3) s')
          fuel acc sh st).2:=by
      intro fuel
      induction fuel with
      | zero=>intros;rfl
      | succ f ih =>
        intro acc sh st
        dsimp only
        rw [p77Fce,p77Fce,p77Fce,p77Fce]
        cases Nat.beq (Nat.land st 8) 0 with
        | true=>dsimp only;rw [p77Fce,p77Fce];rfl
        | false=>dsimp only;rw [p77Fce,p77Fce,p77Fce];exact ih _ _ _
    exact hgen 12 _ 3 _
private def p77PeelW (ap_all an_all :ℕ) (x:P77Row) (v :ℕ) :ℕ :=
 p77Fc (Nat.mul 80 (Nat.add v 1)) fun sh =>
 p77Fc (Nat.land (Nat.shiftRight ap_all sh) p77M80) fun ap =>
 p77Fc (Nat.land (Nat.shiftRight an_all sh) p77M80) fun an =>
 match Nat.ble an ap with
 | true =>
  p77Fc (Nat.land (Nat.shiftRight x.n sh) p77M80) fun xn =>
  match Nat.beq xn 1 with
  | true=>Nat.sub ap an
  | false=>match Nat.beq xn 0 with | true=>0 | false=>Nat.div (Nat.sub ap an) xn
 | false =>
  p77Fc (Nat.land (Nat.shiftRight x.p sh) p77M80) fun xp =>
  match Nat.beq xp 1 with
  | true=>Nat.sub an ap
  | false=>match Nat.beq xp 0 with | true=>0 | false=>Nat.div (Nat.sub an ap) xp
private def p77Uniq (xs:List P77Row) :ℕ :=
 List.rec (motive:=fun _=>ℕ->ℕ->ℕ)
  (fun s1 s2=>Nat.xor s1 s2)
  (fun x _ ih s1 s2=>p77Fc (Nat.lor s1 x.supp) fun s1'=>ih s1' (Nat.lor s2 (Nat.land s1 x.supp)))
  xs 0 0
private def p77PopMaxAux (xs:List P77Row) (best:P77Row) (rest:List P77Row):P77Row×List P77Row :=
 List.rec (motive:=fun _=>P77Row->List P77Row->P77Row×List P77Row)
  (fun best rest=>(best,rest))
  (fun x _ ih best rest=>match Nat.blt best.deg x.deg with | true=>ih x (best ::rest) | false=>ih best (x ::rest))
  xs best rest
private theorem p77PopMaxAux_ok {P:P77Row->Prop} :
  ∀ xs best rest x0 r0,P best->(∀ z∈xs,P z)->(∀ z∈rest,P z) ->
   p77PopMaxAux xs best rest=(x0,r0)->P x0 /\ ∀ z∈r0,P z:=by
 intro xs
 induction xs with
 | nil=>intro best rest x0 r0 hb _ hr heq;cases heq;exact⟨hb,hr⟩
 | cons x xs ih =>
  intro best rest x0 r0 hb hxs hr heq
  unfold p77PopMaxAux at heq;dsimp only at heq
  have hx:P x:=hxs x (List.mem_cons_self ..)
  have hxs' : ∀ z∈xs,P z:=fun z hz=>hxs z (List.mem_cons_of_mem _ hz)
  cases hlt:Nat.blt best.deg x.deg with
  | true =>
   rw [hlt] at heq
   exact ih x (best ::rest) x0 r0 hx hxs'
    (fun z hz=>by rcases List.mem_cons.mp hz with rfl | hm;exact hb;exact hr z hm) heq
  | false =>
   rw [hlt] at heq
   exact ih best (x ::rest) x0 r0 hb hxs'
    (fun z hz=>by rcases List.mem_cons.mp hz with rfl | hm;exact hx;exact hr z hm) heq
private def p77SweepAux (uniq :ℕ) (xs:List P77Row) (ap an ar :ℕ) (rest:List P77Row) :
    FastSumHigh73.Acc×List P77Row :=
  List.rec (motive:=fun _=>ℕ->ℕ->ℕ->List P77Row->FastSumHigh73.Acc×List P77Row)
    (fun ap an ar rest=>(⟨ap,an,ar⟩,rest))
    (fun x _ ih ap an ar rest =>
      p77Fc (Nat.land x.supp uniq) fun u =>
      match Nat.beq u 0 with
      | true=>ih ap an ar (x ::rest)
      | false =>
        p77Fc (p77PeelW ap an x (p77Lg80 (Nat.xor u (Nat.land u (Nat.sub u 1))))) fun w =>
        match Nat.beq w 0 with
        | true=>ih ap an ar rest
        | false =>
          match Nat.beq w 1 with
          | true =>
            p77Fc (Nat.add ap x.p) fun ap' =>
            p77Fc (Nat.add an x.n) fun an' =>
              ih ap' an' (Nat.add ar x.r) rest
          | false =>
            p77Fc (Nat.add ap (Nat.mul w x.p)) fun ap' =>
            p77Fc (Nat.add an (Nat.mul w x.n)) fun an' =>
              ih ap' an' (Nat.add ar (Nat.mul w x.r)) rest)
    xs ap an ar rest
private theorem p77SweepAux_ok {c:Context} (uniq :ℕ) :
  ∀ xs ap an ar rest acc' rest',
   Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩) ->
   (∀ x∈xs,Can c (FastSumHigh73.toCode x.toAcc)) ->
   (∀ x∈rest,Can c (FastSumHigh73.toCode x.toAcc)) ->
   p77SweepAux uniq xs ap an ar rest=(acc',rest') ->
   Can c (FastSumHigh73.toCode acc') /\ ∀ x∈rest',Can c (FastSumHigh73.toCode x.toAcc):=by
 intro xs
 induction xs with
 | nil=>intro ap an ar rest acc' rest' hacc _ hrest heq;cases heq;exact⟨hacc,hrest⟩
 | cons x xs ih =>
  intro ap an ar rest acc' rest' hacc hxs hrest heq
  unfold p77SweepAux at heq;dsimp only at heq;rw [p77Fce] at heq
  have hx:Can c (FastSumHigh73.toCode x.toAcc):=hxs x (List.mem_cons_self ..)
  have hxs' : ∀ z∈xs,Can c (FastSumHigh73.toCode z.toAcc):=fun z hz=>hxs z (List.mem_cons_of_mem _ hz)
  cases hu:Nat.beq (Nat.land x.supp uniq) 0 with
  | true =>
   rw [hu] at heq
   exact ih ap an ar (x ::rest) acc' rest' hacc hxs'
    (fun z hz=>by rcases List.mem_cons.mp hz with rfl | hm;exact hx;exact hrest z hm) heq
  | false =>
   rw [hu] at heq;dsimp only at heq;rw [p77Fce] at heq
   let w:=p77PeelW ap an x
    (p77Lg80 (Nat.xor (Nat.land x.supp uniq) (Nat.land (Nat.land x.supp uniq) (Nat.sub (Nat.land x.supp uniq) 1))))
   cases hw0:Nat.beq w 0 with
   | true =>
    rw [hw0] at heq
    exact ih ap an ar rest acc' rest' hacc hxs' hrest heq
   | false =>
    rw [hw0] at heq;dsimp only at heq
    cases hw1:Nat.beq w 1 with
    | true =>
     rw [hw1] at heq;dsimp only at heq;rw [p77Fce,p77Fce] at heq
     exact ih _ _ _ rest acc' rest' (p77Add1_ok hacc hx) hxs' hrest heq
    | false =>
     rw [hw1] at heq;dsimp only at heq;rw [p77Fce,p77Fce] at heq
     exact ih _ _ _ rest acc' rest' (p77AddW_ok w hacc hx) hxs' hrest heq
private def p77PeelLoop (fuel :ℕ) (rem:List P77Row) (ap an ar s :ℕ):Bool :=
  Nat.rec (motive:=fun _=>List P77Row->ℕ->ℕ->ℕ->ℕ->Bool)
    (fun _ ap an ar _=>FastSumHigh73.overN ⟨ap,an,ar⟩)
    (fun _ ih rem ap an ar s =>
      match rem with
      | []=>FastSumHigh73.overN ⟨ap,an,ar⟩
      | x ::xs =>
        p77Fc (p77Uniq (x ::xs)) fun uniq =>
        match Nat.beq uniq 0 with
        | true =>
          match p77PopMaxAux xs x [] with
          | (best,rest) =>
            p77RVarCPS s fun w s' =>
            p77Fc (Nat.add ap (Nat.mul w best.p)) fun ap' =>
            p77Fc (Nat.add an (Nat.mul w best.n)) fun an' =>
              ih rest ap' an' (Nat.add ar (Nat.mul w best.r)) s'
        | false =>
          match p77SweepAux uniq (x ::xs) ap an ar [] with
          | (⟨ap1,an1,ar1⟩,rest)=>ih rest ap1 an1 ar1 s)
    fuel rem ap an ar s
private theorem p77PeelLoop_ok {c:Context} :
  ∀ fuel rem ap an ar s,
   Can c (FastSumHigh73.toCode ⟨ap,an,ar⟩) ->
   (∀ x∈rem,Can c (FastSumHigh73.toCode x.toAcc)) ->
   p77PeelLoop fuel rem ap an ar s=true->False:=by
 intro fuel
 induction fuel with
 | zero =>
  intro rem ap an ar s hacc _ heq
  unfold p77PeelLoop at heq;dsimp only at heq
  exact excess hacc (FastSumHigh73.overN_sound _ heq)
 | succ f ih =>
  intro rem ap an ar s hacc hrem heq
  unfold p77PeelLoop at heq;dsimp only at heq
  cases rem with
  | nil =>
   dsimp only at heq
   exact excess hacc (FastSumHigh73.overN_sound _ heq)
  | cons x xs =>
   dsimp only at heq;rw [p77Fce] at heq
   cases hu:Nat.beq (p77Uniq (x ::xs)) 0 with
   | true =>
    rw [hu] at heq;dsimp only at heq
    cases hp:p77PopMaxAux xs x [] with
    | mk best rest =>
     rw [hp] at heq;dsimp only at heq
     rw [p77RVarCPS_eq] at heq;rw [p77Fce,p77Fce] at heq
     have hpm:=p77PopMaxAux_ok xs x [] best rest
      (hrem x (List.mem_cons_self ..)) (fun z hz=>hrem z (List.mem_cons_of_mem _ hz))
      (fun _ hm=>nomatch hm) hp
     exact ih rest _ _ _ _ (p77AddW_ok (p77RVar s).1 hacc hpm.1) hpm.2 heq
   | false =>
    rw [hu] at heq;dsimp only at heq
    cases hsw:p77SweepAux (p77Uniq (x ::xs)) (x ::xs) ap an ar [] with
    | mk acc1 rest =>
     cases acc1 with
     | mk ap1 an1 ar1 =>
      rw [hsw] at heq;dsimp only at heq
      have hs:=p77SweepAux_ok _ (x ::xs) ap an ar [] ⟨ap1,an1,ar1⟩ rest hacc hrem (fun _ hm=>nomatch hm) hsw
      exact ih rest ap1 an1 ar1 s hs.1 hs.2 heq
private def p77ThPeel (pa:RArray P77PA) (mk s :ℕ):Bool :=
 match p77MaskRows pa 18 0 mk [] with
 | []=>false
 | x ::xs =>
  match p77PopMaxAux xs x [] with
  | (best,rest) =>
   p77RVarCPS s fun w s' =>
   p77Fc (Nat.mul w best.p) fun ap0 =>
   p77Fc (Nat.mul w best.n) fun an0 =>
    p77PeelLoop 64 rest ap0 an0 (Nat.mul w best.r) s'
private theorem p77ThPeel_ok {c:Context} {a:At} {mk s :ℕ}
    (hok:p77ThPeel (p77MapAt a) mk s=true):p77SatM c a mk:=by
  by_contra h
  unfold p77ThPeel at hok
  cases hmr:p77MaskRows (p77MapAt a) 18 0 mk [] with
  | nil=>rw [hmr] at hok;cases hok
  | cons x xs =>
    rw [hmr] at hok;dsimp only at hok
    have hrows : ∀ z∈x ::xs,Can c (FastSumHigh73.toCode z.toAcc):=by
      have hm0:=p77MaskRows_ok h 18 0 [] (fun _ hm=>nomatch hm)
      have hsh0:Nat.shiftRight mk 0=mk:=rfl
      rw [hsh0,hmr] at hm0;exact hm0
    cases hp:p77PopMaxAux xs x [] with
    | mk best rest =>
      rw [hp] at hok;dsimp only at hok
      rw [p77RVarCPS_eq] at hok;simp only [p77Fce] at hok
      have hpm:=p77PopMaxAux_ok xs x [] best rest
        (hrows x (List.mem_cons_self ..)) (fun z hz=>hrows z (List.mem_cons_of_mem _ hz))
        (fun _ hm=>nomatch hm) hp
      have hcan:Can c (FastSumHigh73.toCode ⟨Nat.mul (p77RVar s).1 best.p,
          Nat.mul (p77RVar s).1 best.n,Nat.mul (p77RVar s).1 best.r⟩):=by
        have h0:(⟨Nat.mul (p77RVar s).1 best.p,Nat.mul (p77RVar s).1 best.n,Nat.mul (p77RVar s).1 best.r⟩ :FastSumHigh73.Acc) =
            FastSumHigh73.addN ⟨0,0,0⟩ (p77RVar s).1 best.toAcc:=by
          simp [FastSumHigh73.addN,P77Row.toAcc,Nat.add_eq]
        rw [h0,FastSumHigh73.addN_eq]
        exact combine _ hpm.1 (zero_ok c)
      exact p77PeelLoop_ok 64 rest _ _ _ _ hcan hpm.2 hok
private def p77ThCheck (pa:RArray P77PA) (mk s :ℕ):Bool :=
 match Nat.beq (Nat.land s 1) 0 with
 | true =>
  p77Fc (Nat.land (Nat.shiftRight s 1) 31) fun bw =>
  match Nat.beq bw 0 with
  | true =>
   match p77MaskDir1 pa 18 0 mk 0 0 0 with
   | (ap,an,ar)=>FastSumHigh73.overN ⟨ap,an,ar⟩
  | false =>
   p77Fc (Nat.sub (Nat.shiftLeft 1 bw) 1) fun wMask =>
   match p77MaskDir pa bw wMask 18 0 mk 0 0 0 (Nat.shiftRight s 6) with
   | (ap,an,ar,_)=>FastSumHigh73.overN ⟨ap,an,ar⟩
 | false =>
  p77ThPeel pa mk (Nat.shiftRight s 1)
private theorem p77ThCheck_ok {c:Context} {a:At} {mk s :ℕ}
  (hok:p77ThCheck (p77MapAt a) mk s=true):p77SatM c a mk:=by
 unfold p77ThCheck at hok
 cases hm:Nat.beq (Nat.land s 1) 0 with
 | false=>rw [hm] at hok;exact p77ThPeel_ok hok
 | true =>
  rw [hm] at hok;dsimp only at hok;rw [p77Fce] at hok
  by_contra h
  have hsh0:Nat.shiftRight mk 0=mk:=rfl
  cases hbw:Nat.beq (Nat.land (Nat.shiftRight s 1) 31) 0 with
  | true =>
   rw [hbw] at hok;dsimp only at hok
   cases hmd1:p77MaskDir1 (p77MapAt a) 18 0 mk 0 0 0 with
   | mk ap p1 =>
    rcases p1 with ⟨an,ar⟩
    rw [hmd1] at hok;dsimp only at hok
    have hcan:=p77MaskDir1_ok h 18 0 0 0 0 ap an ar (zero_ok c) (by simpa [hsh0] using hmd1)
    exact excess hcan (FastSumHigh73.overN_sound _ hok)
  | false =>
   rw [hbw] at hok;dsimp only at hok;rw [p77Fce] at hok
   cases hmd:p77MaskDir (p77MapAt a) (Nat.land (Nat.shiftRight s 1) 31)
     (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight s 1) 31)) 1) 18 0 mk 0 0 0 (Nat.shiftRight s 6) with
   | mk ap p1 =>
    rcases p1 with ⟨an,ar,s1⟩
    rw [hmd] at hok;dsimp only at hok
    have hcan:=p77MaskDir_ok h 18 0 0 0 0 (Nat.shiftRight s 6) ap an ar s1 (zero_ok c) (by simpa [hsh0] using hmd)
    exact excess hcan (FastSumHigh73.overN_sound _ hok)
private def p77LoopTh (pa:RArray P77PA) (mkDB thDB:DB) (st :ℕ) :ℕ->Bool
 | 0=>true
 | n + 1=>p77ThCheck pa (mkDB.get (st + n)) (thDB.get (st + n)) && p77LoopTh pa mkDB thDB st n
private theorem p77LoopTh_ok {c:Context} {a:At} {mkDB thDB:DB} (st :ℕ) :
  ∀ n,p77LoopTh (p77MapAt a) mkDB thDB st n=true ->
   ∀ j,st<=j->j < st + n->p77SatM c a (mkDB.get j):=by
 intro n
 induction n with
 | zero=>intro _ j h1 h2;omega
 | succ m ih =>
  intro h j hj1 hj2
  simp only [p77LoopTh,Bool.and_eq_true] at h
  by_cases he:j=st + m
  ·subst he;exact p77ThCheck_ok h.1
  ·exact ih h.2 j hj1 (by omega)
private theorem p77Xor1_eq_inv (i :ℕ):Nat.xor i 1=inv i:=by
 unfold inv
 change i ^^^ 1=_
 have h1:(i ^^^ 1)/2=i/2:=by
  have h:(i ^^^ 1) >>> 1=i >>> 1 ^^^ 1 >>> 1:=Nat.shiftRight_xor_distrib
  simpa [Nat.shiftRight_eq_div_pow] using h
 have h2:(i ^^^ 1) % 2=if i % 2=0 then 1 else 0:=by
  have h:(i ^^^ 1) &&& 1=(i &&& 1) ^^^ (1 &&& 1):=Nat.and_xor_distrib_right
  simp only [Nat.and_one_is_mod] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one i with hm | hm<;>simp [hm]
 split_ifs at h2 ⊢<;>omega
private theorem p77RpStep_ok {db:DB} {top hh m :ℕ} {c:Context} {a:At}
    (good : ∀ j,j < top->p77SatM c a (db.get j))
    (block : ∀ i,m.testBit i=true -> ¬sign c a i)
    (hlt:Nat.blt hh top=true) :
    let t:=db.get hh
    let d:=Nat.xor t (Nat.land t m)
    d≠0/\(d=Nat.shiftLeft 1 (lg d) ->
      ∀ i,(Nat.lor m (Nat.shiftLeft 1 (Nat.xor (lg d) 1))).testBit i=true -> ¬sign c a i):=by
  have hlt':hh < top:=Nat.blt_eq.mp hlt
  obtain⟨j,tj,wj⟩ := good hh hlt'
  have tm:m.testBit j=false:=by
    cases hm:m.testBit j
    ·rfl
    ·exact(block j hm wj).elim
  have td:(Nat.xor (db.get hh) (Nat.land (db.get hh) m)).testBit j=true:=by
    change ((db.get hh) ^^^ ((db.get hh) &&& m)).testBit j=true
    simp [Nat.testBit_xor,Nat.testBit_and,tj,tm]
  refine⟨fun hdz=>by rw [hdz] at td;simp at td,fun heq i hi => ?_⟩
  rw [heq] at td
  change (1 <<< _).testBit j=true at td
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at td
  simp only [decide_eq_true_eq] at td
  change (m ||| (1 <<< (Nat.xor _ 1))).testBit i=true at hi
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with v | rfl
  ·exact block i v
  ·rw [p77Xor1_eq_inv,td];exact inv_sign wj
private theorem p77ResBranch_ok {db:DB} {top hh m :ℕ} {c:Context} {a:At}
    {cont :ℕ->Bool}
    (good : ∀ j,j < top->p77SatM c a (db.get j))
    (block : ∀ i,m.testBit i=true -> ¬sign c a i)
    (hcont : ∀ m',cont m'=true->(∀ i,m'.testBit i=true -> ¬sign c a i)->False)
    (hb :(let t:=db.get hh;let d:=Nat.xor t (Nat.land t m);
      Nat.blt hh top && (Nat.beq d 0 || fc (lg d) fun i=>(Nat.beq d (Nat.shiftLeft 1 i) && cont (Nat.lor m (Nat.shiftLeft 1 (Nat.xor i 1))))))=true):False:=by
  simp only [Bool.and_eq_true,Bool.or_eq_true,fce] at hb
  have hs:=p77RpStep_ok good block hb.1
  rcases hb.2 with hdz | ⟨hpow,hrec⟩
  ·exact hs.1 (Nat.eq_of_beq_eq_true hdz)
  ·exact hcont _ hrec (hs.2 (Nat.eq_of_beq_eq_true hpow))
private def p77ResB0 (db:DB) (top jb jMask n m s :ℕ):Bool :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->Bool)
    (fun _ _=>false)
    (fun _ ih m s =>
      fc (Nat.land s jMask) fun h =>
        let t:=db.get h
        let d:=Nat.xor t (Nat.land t m)
        Nat.blt h top && (Nat.beq d 0 || fc (lg d) fun i=>(Nat.beq d (Nat.shiftLeft 1 i) && ih (Nat.lor m (Nat.shiftLeft 1 (Nat.xor i 1))) (Nat.shiftRight s jb))))
    n m s
private theorem p77ResB0_ok {db:DB} {top jb jMask :ℕ} {c:Context} {a:At}
    (good : ∀ j,j < top->p77SatM c a (db.get j)) :
    ∀ n m s,p77ResB0 db top jb jMask n m s=true ->
      (∀ i,m.testBit i=true -> ¬sign c a i)->False:=by
  intro n
  induction n with
  | zero=>intro _ _ h _;cases h
  | succ k ih =>
    intro m s h block
    have hstep:p77ResB0 db top jb jMask (k + 1) m s =
        (fc (Nat.land s jMask) fun h =>
          let t:=db.get h
          let d:=Nat.xor t (Nat.land t m)
          Nat.blt h top && (Nat.beq d 0 || fc (lg d) fun i=>(Nat.beq d (Nat.shiftLeft 1 i) && p77ResB0 db top jb jMask k (Nat.lor m (Nat.shiftLeft 1 (Nat.xor i 1))) (Nat.shiftRight s jb)))):=rfl
    rw [hstep,fce] at h
    exact p77ResBranch_ok (cont:=fun m'=>p77ResB0 db top jb jMask k m' (Nat.shiftRight s jb)) good block (fun m' hc=>ih m' _ hc) h
private def p77ResBH (db hot:DB) (top kb1 kMask jb1 jMask n m s :ℕ):Bool :=
  Nat.rec (motive:=fun _=>ℕ->ℕ->Bool)
    (fun _ _=>false)
    (fun _ ih m s =>
      match Nat.beq (Nat.land s 1) 0 with
      | true =>
        fc (hot.get (Nat.land (Nat.shiftRight s 1) kMask)) fun h =>
          let t:=db.get h
          let d:=Nat.xor t (Nat.land t m)
          Nat.blt h top && (Nat.beq d 0 || fc (lg d) fun i=>(Nat.beq d (Nat.shiftLeft 1 i) && ih (Nat.lor m (Nat.shiftLeft 1 (Nat.xor i 1))) (Nat.shiftRight s kb1)))
      | false =>
        fc (Nat.land (Nat.shiftRight s 1) jMask) fun h =>
          let t:=db.get h
          let d:=Nat.xor t (Nat.land t m)
          Nat.blt h top && (Nat.beq d 0 || fc (lg d) fun i=>(Nat.beq d (Nat.shiftLeft 1 i) && ih (Nat.lor m (Nat.shiftLeft 1 (Nat.xor i 1))) (Nat.shiftRight s jb1))))
    n m s
private theorem p77ResBH_ok {db hot:DB} {top kb1 kMask jb1 jMask :ℕ} {c:Context} {a:At}
  (good : ∀ j,j < top->p77SatM c a (db.get j)) :
  ∀ n m s,p77ResBH db hot top kb1 kMask jb1 jMask n m s=true ->
   (∀ i,m.testBit i=true -> ¬sign c a i)->False:=by
 intro n
 induction n with
 | zero=>intro _ _ h _;cases h
 | succ k ih =>
  intro m s h block
  have hstep:p77ResBH db hot top kb1 kMask jb1 jMask (k + 1) m s =
    (match Nat.beq (Nat.land s 1) 0 with
    | true =>
     fc (hot.get (Nat.land (Nat.shiftRight s 1) kMask)) fun h =>
      let t:=db.get h
      let d:=Nat.xor t (Nat.land t m)
      Nat.blt h top && (Nat.beq d 0 || fc (lg d) fun i=>(Nat.beq d (Nat.shiftLeft 1 i) && p77ResBH db hot top kb1 kMask jb1 jMask k (Nat.lor m (Nat.shiftLeft 1 (Nat.xor i 1))) (Nat.shiftRight s kb1)))
    | false =>
     fc (Nat.land (Nat.shiftRight s 1) jMask) fun h =>
      let t:=db.get h
      let d:=Nat.xor t (Nat.land t m)
      Nat.blt h top && (Nat.beq d 0 || fc (lg d) fun i=>(Nat.beq d (Nat.shiftLeft 1 i) && p77ResBH db hot top kb1 kMask jb1 jMask k (Nat.lor m (Nat.shiftLeft 1 (Nat.xor i 1))) (Nat.shiftRight s jb1)))):=rfl
  rw [hstep] at h
  cases hf:Nat.beq (Nat.land s 1) 0 with
  | true =>
   rw [hf] at h;dsimp only at h;rw [fce] at h
   exact p77ResBranch_ok (cont:=fun m'=>p77ResBH db hot top kb1 kMask jb1 jMask k m' (Nat.shiftRight s kb1)) good block (fun m' hc=>ih m' _ hc) h
  | false =>
   rw [hf] at h;dsimp only at h;rw [fce] at h
   exact p77ResBranch_ok (cont:=fun m'=>p77ResBH db hot top kb1 kMask jb1 jMask k m' (Nat.shiftRight s jb1)) good block (fun m' hc=>ih m' _ hc) h
private def p77Jb (j :ℕ) :ℕ :=
 if Nat.ble j 256 then 8 else if Nat.ble j 512 then 9 else if Nat.ble j 1024 then 10 else if Nat.ble j 2048 then 11 else 12
private def p77StepB (db hot rpDB:DB) (uMask kb kb1 kMask j :ℕ):Bool :=
 fc j fun j =>
 let s:=rpDB.get j
 let n0:=Nat.land s 63
 let m0:=Nat.lor (db.get j) uMask
 let jb:=p77Jb j
 let jMask:=Nat.sub (Nat.shiftLeft 1 jb) 1
 if Nat.beq kb 0 then
  if Nat.beq n0 63 then p77ResB0 db j jb jMask (Nat.land (Nat.shiftRight s 6) 1023) m0 (Nat.shiftRight s 16)
  else p77ResB0 db j jb jMask n0 m0 (Nat.shiftRight s 6)
 else
  if Nat.beq n0 63 then p77ResBH db hot j kb1 kMask (Nat.add jb 1) jMask (Nat.land (Nat.shiftRight s 6) 1023) m0 (Nat.shiftRight s 16)
  else p77ResBH db hot j kb1 kMask (Nat.add jb 1) jMask n0 m0 (Nat.shiftRight s 6)
private theorem p77StepB_ok {db hot rpDB:DB} {uMask kb kb1 kMask j :ℕ} {c:Context} {a:At}
  (good : ∀ i,i < j->p77SatM c a (db.get i))
  (hu : ∀ i,uMask.testBit i=true -> ¬sign c a i)
  (hok:p77StepB db hot rpDB uMask kb kb1 kMask j=true) :
  p77SatM c a (db.get j):=by
 by_contra hn
 have hblk : ∀ i,(Nat.lor (db.get j) uMask).testBit i=true -> ¬sign c a i:=by
  intro i hi
  change (db.get j ||| uMask).testBit i=true at hi
  simp only [Nat.testBit_or,Bool.or_eq_true] at hi
  rcases hi with t | t
  ·exact fun hs=>hn ⟨i,t,hs⟩
  ·exact hu i t
 unfold p77StepB at hok;rw [fce] at hok;dsimp only at hok
 split_ifs at hok
 ·exact p77ResB0_ok good _ _ _ hok hblk
 ·exact p77ResB0_ok good _ _ _ hok hblk
 ·exact p77ResBH_ok good _ _ _ hok hblk
 ·exact p77ResBH_ok good _ _ _ hok hblk
private def p77LoopB (db hot rpDB:DB) (uMask kb kb1 kMask st :ℕ) :ℕ->Bool
 | 0=>true
 | n + 1=>p77StepB db hot rpDB uMask kb kb1 kMask (st + n) && p77LoopB db hot rpDB uMask kb kb1 kMask st n
private theorem p77LoopB_ok {db hot rpDB:DB} {uMask kb kb1 kMask st :ℕ} {c:Context} {a:At}
  (hu : ∀ i,uMask.testBit i=true -> ¬sign c a i) :
  ∀ n,p77LoopB db hot rpDB uMask kb kb1 kMask st n=true ->
   (∀ i,i < st->p77SatM c a (db.get i)) ->
   ∀ i,i < st + n->p77SatM c a (db.get i):=by
 intro n
 induction n with
 | zero=>intro _ h i hi;exact h i (by omega)
 | succ m ih =>
  intro h hpre
  simp only [p77LoopB,Bool.and_eq_true] at h
  have hm:=ih h.2 hpre
  intro i hi
  by_cases he:i=st + m
  ·subst he;exact p77StepB_ok hm hu h.1
  ·exact hm i (by omega)
private def p77CheckRp (mkDB initC hot rpDB:DB) (ns nu nt kb rpLen :ℕ):Bool :=
 match Nat.ble nu ns && Nat.blt 0 rpLen && Nat.beq (mkDB.get (Nat.sub (Nat.add nt rpLen) 1)) 0 with
 | false=>false
 | true =>
  fc (units initC nu) fun um =>
  fc (Nat.sub (Nat.shiftLeft 1 kb) 1) fun kMask =>
  fc (Nat.add kb 1) fun kb1 =>
   p77LoopB mkDB hot rpDB um kb kb1 kMask nt rpLen
private def p77CheckAll (pa:RArray P77PA) (mkDB initC thDB hot rpDB:DB)
  (ns nu nTh kb rpLen :ℕ):Bool :=
 p77LoopTh pa mkDB thDB ns nTh && p77CheckRp mkDB initC hot rpDB ns nu (ns + nTh) kb rpLen
private theorem p77Close (a:At) (pa:RArray P77PA) (hpa:pa=p77MapAt a)
    (initC derDB thDB hot rpDB:DB)
    (ns nu nTh kb rpLen :ℕ)
    (hAll:p77CheckAll pa (RArray.branch ns (p77MapMask initC) derDB) initC thDB hot rpDB ns nu nTh kb rpLen=true)
    (c:Context) (start:know c a initC ns):False:=by
  subst hpa
  unfold p77CheckAll at hAll
  rw [Bool.and_eq_true] at hAll
  rcases hAll with ⟨hTh,hRp⟩
  unfold p77CheckRp at hRp
  cases hchk:(Nat.ble nu ns && Nat.blt 0 rpLen && Nat.beq ((RArray.branch ns (p77MapMask initC) derDB).get (Nat.sub (Nat.add (ns + nTh) rpLen) 1)) 0) with
  | false=>rw [hchk] at hRp;cases hRp
  | true =>
    rw [hchk] at hRp;dsimp only at hRp;rw [fce,fce,fce] at hRp
    rw [Bool.and_eq_true,Bool.and_eq_true] at hchk
    have hle:nu<=ns:=Nat.ble_eq.mp hchk.1.1
    have hpos:0 < rpLen:=Nat.blt_eq.mp hchk.1.2
    have hzero:(RArray.branch ns (p77MapMask initC) derDB).get (Nat.sub (Nat.add (ns + nTh) rpLen) 1)=0 :=
      Nat.eq_of_beq_eq_true hchk.2
    have hum : ∀ i,(units initC nu).testBit i=true -> ¬sign c a i :=
      units_ok nu (fun j hj=>pre_ok start j (Nat.lt_of_lt_of_le hj hle))
    have hdb0 : ∀ i,i < ns + nTh->p77SatM c a ((RArray.branch ns (p77MapMask initC) derDB).get i):=by
      intro i hi
      by_cases hlt:i < ns
      · rw [p77Branch_left ns (p77MapMask initC) derDB i hlt,p77MapMask_get,mFe]
        exact mlit.mp (pre_ok start i hlt)
      ·exact p77LoopTh_ok ns nTh hTh i (by omega) hi
    have hdb1:=p77LoopB_ok hum rpLen hRp hdb0
    obtain⟨b,hb,_⟩ := hdb1 (Nat.sub (Nat.add (ns + nTh) rpLen) 1) (by change (ns + nTh + rpLen)-1 < ns + nTh + rpLen;omega)
    rw [hzero] at hb;simp at hb
private def p77GAt:At:=(b 535 (b 267 (b 133 (b 66 (b 33 (b 16 (b 8 (b 4 (b 2 (b 1 (l (v 0)) (l (C 1 (G 0)))) (b 3 (l (v 1)) (l (V 0 (G 1))))) (b 6 (b 5 (l (C 1 (N 3 (M0 2 4)))) (l (V 2 (N 3 (M0 2 4))))) (b 7 (l (N 2 (V 3 (M0 (-2) 4)))) (l (V 0 (N 1 (V 3 (N 5 (M0 (-2) 6))))))))) (b 12 (b 10 (b 9 (l (G 5)) (l (V 0 (N 1 (V 3 (G 5)))))) (b 11 (l (N 0 (V 1 (N 3 (V 5 (M0 2 6)))))) (l (v 3)))) (b 14 (b 13 (l (V 1 (v 7))) (l (V 3 (V 7 (N2 8 (G 9)))))) (b 15 (l (N 3 (N 7 (T 8 (v 9))))) (l (N 8 (V 10 (M0 (-2) 11)))))))) (b 24 (b 20 (b 18 (b 17 (l (V 8 (N 10 (M0 2 11)))) (l (v 5))) (b 19 (l (N 5 (M0 2 10))) (l (C 1 (V 5 (M0 (-2) 13)))))) (b 22 (b 21 (l (N 5 (M0 2 13))) (l (T 1 (V 12 (M0 (-2) 13))))) (b 23 (l (v 15)) (l (N2 5 (V 10 (v 15))))))) (b 28 (b 26 (b 25 (l (G 15)) (l (T 5 (N 10 (G 15))))) (b 27 (l (T 1 (N 14 (v 15)))) (l (v 9)))) (b 30 (b 29 (l (C 1 (G 9))) (l (v 17))) (b 31 (l (V 8 (N 16 (M0 (-2) 18)))) (b 32 (l (N 8 (V 16 (M0 2 18)))) (l (N 18 (V 19 (M0 (-2) 20)))))))))) (b 49 (b 41 (b 37 (b 35 (b 34 (l (V 18 (N 19 (M0 2 20)))) (l (N 5 (V 10 (G 13))))) (b 36 (l (N 1 (N 3 (N 5 (V 10 (M0 (-2) 21)))))) (l (V 1 (V 3 (V 5 (N 10 (M0 2 21)))))))) (b 39 (b 38 (l (V 13 (G 22))) (l (N 5 (V 10 (G 22))))) (b 40 (l (N 13 (v 22))) (l (V 5 (N 10 (v 22))))))) (b 45 (b 43 (b 42 (l (V 1 (V 3 (T 21 (G 22))))) (l (V 0 (M (-4) 1 (M (-4) 5 (v 24)))))) (b 44 (l (N2 1 (N 3 (N2 5 (V 7 (v 24)))))) (l (N 0 (M 4 1 (M 4 5 (G 24))))))) (b 47 (b 46 (l (T 1 (V 3 (T 5 (N 7 (G 24)))))) (l (M (-3) 1 (N 3 (v 25))))) (b 48 (l (N 24 (v 25))) (l (M 3 1 (V 3 (G 25)))))))) (b 57 (b 53 (b 51 (b 50 (l (V 24 (G 25))) (l (V 23 (G 25)))) (b 52 (l (N 23 (v 25))) (l (C 1 (V 23 (M0 4 26)))))) (b 55 (b 54 (l (V 17 (V 21 (v 28)))) (l (V 20 (V 26 (v 28))))) (b 56 (l (N 17 (N 21 (G 28)))) (l (N 20 (N 26 (G 28))))))) (b 61 (b 59 (b 58 (l (M 4 17 (N 23 (v 29)))) (l (V 16 (M 4 26 (v 29))))) (b 60 (l (M (-4) 17 (V 23 (G 29)))) (l (N 16 (M (-4) 26 (G 29)))))) (b 63 (b 62 (l (G 27)) (l (N 27 (v 28)))) (b 64 (l (v 30)) (b 65 (l (v 11)) (l (v 20))))))))) (b 99 (b 82 (b 74 (b 70 (b 68 (b 67 (l (G 11)) (l (C (-1) (v 31)))) (b 69 (l (v 31)) (l (G 20)))) (b 72 (b 71 (l (G 0)) (l (V 9 (G 31)))) (b 73 (l (N 9 (v 31))) (l (V 14 (N 16 (M0 (-2) 33))))))) (b 78 (b 76 (b 75 (l (N 14 (V 16 (M0 2 33)))) (l (v 27))) (b 77 (l (C (-1) (v 3))) (l (C (-1) (T 1 (N 5 (v 12))))))) (b 80 (b 79 (l (v 34)) (l (M 3 1 (V 12 (v 26))))) (b 81 (l (C 1 (N 0 (M 4 21 (v 23))))) (l (C (-2) (v 3))))))) (b 90 (b 86 (b 84 (b 83 (l (C 1 (v 12))) (l (v 21))) (b 85 (l (v 35)) (l (V 0 (N 1 (V 3 (N 10 (V 13 (v 35))))))))) (b 88 (b 87 (l (G 35)) (l (N 0 (V 1 (N 3 (V 10 (N 13 (G 35)))))))) (b 89 (l (C 1 (V 35 (M0 (-2) 36)))) (l (V 3 (N 8 (N 11 (V 19 (V 21 (v 36)))))))))) (b 94 (b 92 (b 91 (l (T 3 (N 12 (M 4 21 (M (-4) 34 (M0 2 38)))))) (l (N2 3 (V 12 (M (-4) 21 (M 4 34 (M0 (-2) 38))))))) (b 93 (l (T 3 (N 8 (N2 11 (V 14 (M 4 21 (M0 2 39))))))) (l (N2 3 (V 8 (T 11 (N 14 (M (-4) 21 (M0 (-2) 39))))))))) (b 96 (b 95 (l (V 3 (N 8 (N2 11 (T 21 (N 26 (v 40))))))) (l (N 3 (V 8 (T 11 (N2 21 (V 26 (G 40)))))))) (b 97 (l (V 3 (N 8 (N 11 (V 21 (N 37 (v 41))))))) (b 98 (l (N 3 (V 8 (V 11 (N 21 (V 37 (G 41))))))) (l (V 38 (G 39))))))))) (b 116 (b 107 (b 103 (b 101 (b 100 (l (v 38)) (l (N 38 (v 39)))) (b 102 (l (v 39)) (l (G 38)))) (b 105 (b 104 (l (G 39)) (l (V 40 (G 41)))) (b 106 (l (N 39 (v 40))) (l (N 40 (v 41)))))) (b 111 (b 109 (b 108 (l (N 39 (v 41))) (l (V 39 (G 40)))) (b 110 (l (V 39 (G 41))) (l (C (-1) (v 1))))) (b 113 (b 112 (l (C 1 (G 5))) (l (C (-1) (v 34)))) (b 114 (l (G 17)) (b 115 (l (V 11 (G 20))) (l (N 11 (v 20)))))))) (b 124 (b 120 (b 118 (b 117 (l (V 9 (G 16))) (l (N 9 (v 16)))) (b 119 (l (N 8 (N 14 (M0 2 27)))) (l (C 2 (G 3))))) (b 122 (b 121 (l (C (-2) (v 7))) (l (G 7))) (b 123 (l (C (-2) (v 27))) (l (C (-2) (v 12)))))) (b 128 (b 126 (b 125 (l (V 8 (V 14 (M0 (-2) 27)))) (l (N 17 (v 37)))) (b 127 (l (V 17 (G 37))) (l (V 1 (T 17 (v 18)))))) (b 130 (b 129 (l (C 1 (M 3 0 (M (-3) 1 (V 3 (M0 (-2) 46)))))) (l (M (-3) 0 (M 3 1 (N 3 (M0 2 46)))))) (b 131 (l (V 46 (G 47))) (b 132 (l (T 0 (N 1 (V 13 (G 47))))) (l (N 46 (v 47))))))))))) (b 200 (b 166 (b 149 (b 141 (b 137 (b 135 (b 134 (l (N2 0 (V 1 (N 13 (v 47))))) (l (C 1 (N 3 (N 47 (v 48)))))) (b 136 (l (G 48)) (l (C (-1) (V 3 (V 47 (G 48))))))) (b 139 (b 138 (l (V 48 (G 49))) (l (V 0 (V 8 (T 37 (G 49)))))) (b 140 (l (N 48 (v 49))) (l (N 0 (N 8 (N2 37 (v 49)))))))) (b 145 (b 143 (b 142 (l (V 0 (N 9 (M0 4 37)))) (l (V 0 (M (-4) 11 (M0 4 37))))) (b 144 (l (N 0 (V 9 (M0 (-4) 37)))) (l (V 9 (M0 (-4) 11))))) (b 147 (b 146 (l (N 9 (M0 4 11))) (l (V 16 (M0 (-4) 20)))) (b 148 (l (N 0 (M (-4) 17 (M0 4 20)))) (l (N 16 (M0 4 20))))))) (b 157 (b 153 (b 151 (b 150 (l (V 21 (V 26 (M0 (-2) 51)))) (l (N 21 (N 26 (M0 2 51))))) (b 152 (l (V 21 (N 26 (M0 (-8) 53)))) (l (C 7 (N 21 (V 26 (M0 8 53))))))) (b 155 (b 154 (l (N2 26 (M (-8) 53 (v 54)))) (l (V 11 (N 37 (M0 (-4) 55))))) (b 156 (l (N 11 (V 37 (M0 4 55)))) (l (V 38 (M0 (-4) 56)))))) (b 161 (b 159 (b 158 (l (N 38 (M0 4 56))) (l (V 39 (M0 (-4) 57)))) (b 160 (l (N 39 (M0 4 57))) (l (N 40 (M0 4 58))))) (b 163 (b 162 (l (V 41 (M0 (-4) 59))) (l (N 41 (M0 4 59)))) (b 164 (l (V 56 (V 58 (M0 (-2) 60)))) (b 165 (l (C 1 (N 56 (N 58 (M0 2 60))))) (l (V 52 (M0 (-2) 62))))))))) (b 183 (b 174 (b 170 (b 168 (b 167 (l (C 1 (N 52 (M0 2 62)))) (l (V 56 (V 58 (N2 60 (v 61)))))) (b 169 (l (V 52 (V 57 (N 59 (V 61 (M0 (-2) 62)))))) (l (V 56 (M0 (-2) 63))))) (b 172 (b 171 (l (C 1 (N 56 (M0 2 63)))) (l (C 1 (N 55 (M0 2 64))))) (b 173 (l (V 56 (V 57 (V 61 (M0 (-2) 63))))) (l (V 55 (V 57 (N 59 (V 61 (M0 (-2) 64))))))))) (b 178 (b 176 (b 175 (l (V 57 (M0 (-2) 65))) (l (C 1 (N 57 (M0 2 65))))) (b 177 (l (V 56 (V 57 (V 61 (M0 (-2) 65))))) (l (C 1 (N 52 (N 56 (N 58 (M0 2 66)))))))) (b 180 (b 179 (l (V 52 (V 56 (V 58 (V 61 (M0 (-2) 66)))))) (l (V 52 (V 57 (N 58 (V 61 (M0 (-2) 62))))))) (b 181 (l (M 9 1 (M 3 12 (N 14 (N 21 (V 54 (M0 4 61))))))) (b 182 (l (M 47 1 (M (-4) 2 (M 5 3 (M (-4) 8 (M 14 12 (N 14 (M 8 18 (T 21 (M (-12) 27 (M (-8) 30 (M 4 34 (M 4 37 (M0 2 54)))))))))))))) (l (M 5 1 (N2 2 (V 12 (N 14 (N 18 (V 27 (N 30 (N 34 (v 61))))))))))))))) (b 191 (b 187 (b 185 (b 184 (l (M 14 1 (N2 2 (T 3 (N 8 (M 4 12 (T 18 (V 21 (N 27 (M (-4) 30 (V 34 (M0 2 54)))))))))))) (l (M 5 1 (N2 2 (V 3 (V 12 (V 21 (N 27 (M (-4) 30 (v 34)))))))))) (b 186 (l (M 46 1 (M (-15) 2 (M 7 3 (N2 8 (M 10 12 (M 4 18 (M 7 21 (M (-7) 27 (M (-27) 30 (M 34 34 (M0 2 54)))))))))))) (l (M 39 1 (V 2 (V 8 (M 9 12 (M (-3) 14 (T 18 (M (-3) 21 (N 27 (M (-17) 30 (M 18 34 (M 3 54 (M0 17 61))))))))))))))) (b 189 (b 188 (l (C (-1) (M (-20) 1 (M 3 2 (N 3 (M (-6) 12 (T 14 (T 21 (N2 34 (N2 54 (M0 (-8) 61))))))))))) (l (C (-1) (V 3 (M0 (-2) 4))))) (b 190 (l (C (-1) (V 56 (V 57 (V 61 (M0 (-2) 63)))))) (l (N 56 (M0 2 63)))))) (b 195 (b 193 (b 192 (l (N 57 (M0 2 65))) (l (C (-5) (M 8 1 (N2 2 (T 3 (T 12 (V 18 (T 21 (N2 27 (M0 (-8) 30))))))))))) (b 194 (l (C (-1) (G 53))) (l (C (-1) (v 19))))) (b 197 (b 196 (l (C (-1) (G 55))) (l (C (-2) (v 15)))) (b 198 (l (C (-1) (v 53))) (b 199 (l (C (-2) (N 56 (N 57 (N 61 (M0 2 63)))))) (l (C (-1) (G 51)))))))))) (b 233 (b 216 (b 208 (b 204 (b 202 (b 201 (l (G 4)) (l (C (-1) (V 3 (G 4))))) (b 203 (l (N 39 (v 65))) (l (C (-1) (N 0 (V 16 (V 18 (N 21 (N2 37 (N 39 (T 55 (M0 2 57)))))))))))) (b 206 (b 205 (l (N 7 (N 9 (M 3 11 (V 16 (v 18)))))) (l (C (-1) (T 1 (V 5 (N 10 (V 12 (N2 13 (V 22 (V 34 (N 38 (M0 3 56)))))))))))) (b 207 (l (C (-1) (V 5 (N 9 (N 10 (V 11 (V 16 (V 18 (v 31))))))))) (l (C (-1) (N 3 (V 5 (V 8 (N 9 (N 10 (M 4 11 (N 14 (V 16 (N2 21 (V 33 (G 39)))))))))))))))) (b 212 (b 210 (b 209 (l (C (-1) (N2 0 (V 1 (N 3 (V 5 (V 8 (V 11 (N 13 (N 17 (N2 21 (V 22 (M (-3) 26 (N 29 (N 35 (M (-3) 37 (N 40 (M0 3 55)))))))))))))))))) (l (C (-1) (N2 0 (V 1 (V 5 (V 6 (N 10 (V 11 (N 13 (V 22 (N 37 (V 47 (N 48 (v 49))))))))))))))) (b 211 (l (V 3 (M0 (-2) 4))) (l (v 16)))) (b 214 (b 213 (l (C 1 (G 16))) (l (M (-4) 27 (v 29)))) (b 215 (l (C 1 (G 31))) (l (C (-1) (v 32))))))) (b 224 (b 220 (b 218 (b 217 (l (C 1 (G 32))) (l (v 32))) (b 219 (l (V 16 (G 32))) (l (N 16 (v 32))))) (b 222 (b 221 (l (C 1 (N 1 (G 34)))) (l (V 0 (G 34)))) (b 223 (l (V 0 (N 1 (V 3 (N 5 (M0 2 19)))))) (l (v 37))))) (b 228 (b 226 (b 225 (l (G 37)) (l (N 18 (v 45)))) (b 227 (l (V 18 (v 45))) (l (V 1 (V 7 (N 10 (V 13 (v 47)))))))) (b 230 (b 229 (l (G 47)) (l (N 1 (N 7 (V 10 (N 13 (G 47))))))) (b 231 (l (C 1 (V 47 (M0 (-2) 48)))) (b 232 (l (V 1 (N 11 (V 21 (V 45 (v 48)))))) (l (V 20 (G 49))))))))) (b 250 (b 241 (b 237 (b 235 (b 234 (l (N 11 (v 49))) (l (N 20 (v 49)))) (b 236 (l (M 28 1 (N 2 (V 3 (M (-4) 8 (M 6 12 (M (-4) 14 (M 11 18 (N2 27 (M (-6) 30 (M0 3 45))))))))))) (l (V 8 (M0 (-2) 50))))) (b 239 (b 238 (l (C 1 (N 8 (M0 2 50)))) (l (C (-1) (V 8 (M0 (-2) 50))))) (b 240 (l (V 3 (G 5))) (l (N2 5 (v 7)))))) (b 245 (b 243 (b 242 (l (C 1 (M 3 0 (M (-3) 1 (V 3 (M0 (-2) 51)))))) (l (M (-3) 0 (M 3 1 (N 3 (M0 2 51)))))) (b 244 (l (V 51 (G 52))) (l (T 0 (N 1 (V 13 (G 52))))))) (b 247 (b 246 (l (N 51 (v 52))) (l (N2 0 (V 1 (N 13 (v 52)))))) (b 248 (l (v 53)) (b 249 (l (C 1 (N 3 (N 52 (v 53))))) (l (G 53))))))) (b 258 (b 254 (b 252 (b 251 (l (C (-1) (V 3 (V 52 (G 53))))) (l (N 53 (v 54)))) (b 253 (l (N 0 (N 8 (N2 37 (v 54))))) (l (V 0 (N 1 (V 3 (N 5 (T 18 (M 4 20 (T 37 (G 54))))))))))) (b 256 (b 255 (l (N 0 (M 4 11 (M0 (-4) 37)))) (l (V 0 (N 16 (M0 4 17))))) (b 257 (l (V 0 (M 4 17 (M0 (-4) 20)))) (l (N 0 (V 16 (M0 (-4) 17))))))) (b 262 (b 260 (b 259 (l (V 9 (N 16 (M 4 17 (M0 (-4) 37))))) (l (V 9 (M 4 17 (T 18 (M0 (-2) 45)))))) (b 261 (l (N 9 (V 16 (M (-4) 17 (M0 4 37))))) (l (V 16 (T 18 (M 4 37 (M0 (-2) 45))))))) (b 264 (b 263 (l (N 9 (M (-4) 17 (N2 18 (M0 2 45))))) (l (N 16 (N2 18 (M (-4) 37 (M0 2 45)))))) (b 265 (l (V 55 (v 56))) (b 266 (l (G 56)) (l (N 55 (G 56)))))))))))) (b 401 (b 334 (b 300 (b 283 (b 275 (b 271 (b 269 (b 268 (l (V 27 (G 56))) (l (N 27 (v 56)))) (b 270 (l (V 17 (N 20 (V 21 (G 26))))) (l (V 17 (V 21 (G 55)))))) (b 273 (b 272 (l (N 17 (V 20 (N 21 (v 26))))) (l (V 20 (V 26 (G 55))))) (b 274 (l (N 17 (N 21 (v 55)))) (l (N 20 (N 26 (v 55))))))) (b 279 (b 277 (b 276 (l (N 8 (N 14 (T 17 (V 18 (N2 26 (G 45))))))) (l (N 8 (N 14 (T 17 (N2 37 (M0 (-2) 55))))))) (b 278 (l (V 8 (V 14 (N2 17 (N 18 (T 26 (v 45))))))) (l (N 18 (T 26 (N2 37 (V 45 (M0 (-2) 55)))))))) (b 281 (b 280 (l (V 8 (V 14 (N2 17 (T 37 (M0 2 55)))))) (l (V 18 (N2 26 (T 37 (N 45 (M0 2 55))))))) (b 282 (l (N 8 (N 14 (V 18 (T 20 (N2 21 (G 45))))))) (l (N 8 (N2 11 (N 14 (T 20 (M0 (-2) 55)))))))))) (b 291 (b 287 (b 285 (b 284 (l (V 8 (T 11 (V 14 (N2 20 (M0 2 55)))))) (l (N2 11 (N2 17 (N 18 (v 45)))))) (b 286 (l (N 18 (N2 20 (N2 37 (v 45))))) (l (T 11 (T 17 (V 18 (G 45))))))) (b 289 (b 288 (l (V 11 (V 17 (N 20 (G 37))))) (l (V 18 (T 20 (T 37 (G 45)))))) (b 290 (l (N 11 (N 17 (V 20 (v 37))))) (l (C (-1) (M (-18) 1 (V 2 (N 3 (V 8 (M (-5) 12 (V 14 (M (-4) 18 (M 6 27 (M0 (-2) 45)))))))))))))) (b 295 (b 293 (b 292 (l (C (-1) (G 4))) (l (N 3 (M0 2 4)))) (b 294 (l (v 50)) (l (C (-1) (v 4))))) (b 297 (b 296 (l (C (-1) (M 3 1 (V 12 (v 26))))) (l (C (-1) (N 5 (M0 2 13))))) (b 298 (l (C (-1) (v 48))) (b 299 (l (C (-1) (G 41))) (l (C (-1) (G 33))))))))) (b 317 (b 308 (b 304 (b 302 (b 301 (l (C (-3) (v 53))) (l (C (-11) (M (-11) 0 (M 8 1 (M (-30) 2 (M 33 3 (M 48 4 (M 12 5 (M (-102) 7 (M 49 8 (M (-6) 9 (M 43 10 (M 68 11 (M 50 12 (M 40 13 (M (-12) 14 (M (-5) 16 (M 8 17 (M (-7) 18 (T 20 (M 15 21 (M 7 23 (M (-58) 24 (M 22 25 (M 10 26 (M 23 27 (M 12 29 (M (-13) 32 (M 8 35 (M 8 37 (M 7 39 (M 14 40 (M (-26) 45 (M (-142) 47 (M 18 48 (M0 34 55))))))))))))))))))))))))))))))))))))) (b 303 (l (V 1 (G 30))) (l (V 14 (M0 (-2) 33))))) (b 306 (b 305 (l (C (-2) (v 30))) (l (G 30))) (b 307 (l (C (-3) (G 12))) (l (N2 11 (N 18 (T 21 (V 45 (M0 (-2) 55))))))))) (b 312 (b 310 (b 309 (l (V 21 (N 26 (M0 (-64) 65)))) (l (N 21 (V 26 (M0 64 65))))) (b 311 (l (C (-1) (M (-152) 1 (M 19 2 (M (-19) 3 (M (-38) 12 (M (-38) 18 (N 21 (M 75 27 (M 21 30 (M0 (-38) 45))))))))))) (l (v 4)))) (b 314 (b 313 (l (C (-1) (v 65))) (l (C 1 (N 14 (M0 2 33))))) (b 315 (l (v 47)) (b 316 (l (V 11 (G 49))) (l (N 18 (V 45 (M0 (-2) 49))))))))) (b 325 (b 321 (b 319 (b 318 (l (V 0 (V 8 (M0 2 37)))) (l (V 0 (V 8 (T 37 (G 54)))))) (b 320 (l (T 11 (V 18 (N2 21 (N 45 (M0 2 55)))))) (l (C 3 (N 20 (M0 4 68)))))) (b 323 (b 322 (l (M (-4) 68 (v 69))) (l (N 17 (V 20 (M0 (-2) 70))))) (b 324 (l (V 17 (N 20 (M0 2 70)))) (l (C 3 (V 17 (N 20 (M0 4 71)))))))) (b 329 (b 327 (b 326 (l (N2 17 (V 69 (M0 (-4) 71)))) (l (C 3 (V 17 (V 26 (N 55 (M0 4 72))))))) (b 328 (l (N2 17 (V 69 (M0 (-4) 72)))) (l (T 1 (N2 2 (T 3 (T 18 (V 21 (V 26 (M0 6 69)))))))))) (b 331 (b 330 (l (C (-1) (M (-23) 1 (M 9 2 (M (-9) 3 (M (-28) 18 (N 21 (M 21 27 (V 30 (M (-24) 45 (M0 (-19) 69))))))))))) (l (C (-1) (G 70)))) (b 332 (l (C (-1) (v 70))) (b 333 (l (C 2 (N 20 (M0 4 68)))) (l (C (-1) (v 45)))))))))) (b 367 (b 350 (b 342 (b 338 (b 336 (b 335 (l (C (-1) (G 68))) (l (C (-1) (V 1 (T 17 (v 18)))))) (b 337 (l (V 8 (V 14 (N 18 (N2 20 (T 21 (v 45))))))) (l (C 1 (N 38 (N 40 (M0 2 57))))))) (b 340 (b 339 (l (V 38 (V 40 (N2 57 (v 58))))) (l (V 38 (M0 (-2) 60)))) (b 341 (l (C 1 (N 38 (M0 2 60)))) (l (C 1 (N 11 (V 37 (M0 2 61)))))))) (b 346 (b 344 (b 343 (l (V 38 (V 39 (V 58 (M0 (-2) 60))))) (l (V 11 (N 37 (V 39 (N 41 (V 58 (M0 (-2) 61)))))))) (b 345 (l (V 39 (M0 (-2) 62))) (l (C 1 (N 39 (M0 2 62)))))) (b 348 (b 347 (l (V 38 (V 39 (V 58 (M0 (-2) 62))))) (l (M 24 1 (T 8 (M 7 12 (M (-3) 14 (N 18 (N2 21 (M (-6) 27 (T 34 (M 3 45 (M0 2 58)))))))))))) (b 349 (l (M 49 1 (N 2 (V 3 (M 12 12 (M (-4) 14 (M 4 18 (N2 21 (V 26 (M (-10) 27 (M (-8) 30 (M 4 45 (M0 2 58))))))))))))) (l (M 18 1 (N 2 (V 3 (V 8 (M 5 12 (N2 14 (M (-4) 27 (M (-4) 30 (T 45 (M0 2 58))))))))))))))) (b 358 (b 354 (b 352 (b 351 (l (M 25 1 (N 2 (V 3 (M 7 12 (M (-3) 14 (M 3 18 (N2 21 (M (-6) 27 (N 30 (M 3 45 (M0 2 58)))))))))))) (l (M 20 1 (M (-4) 2 (M 4 3 (M 3 8 (M 5 12 (M (-3) 14 (M (-4) 21 (M (-6) 27 (N 30 (T 34 (M 6 45 (M0 4 58)))))))))))))) (b 353 (l (M 34 1 (M (-5) 2 (M 5 3 (V 8 (M 10 12 (M (-3) 14 (T 18 (M (-3) 21 (M (-11) 27 (M (-10) 30 (V 34 (M 4 45 (M0 4 58)))))))))))))) (l (M 130 1 (M (-17) 2 (M 17 3 (M 24 8 (M 38 12 (M (-21) 14 (M (-10) 18 (M (-31) 21 (M (-43) 27 (M (-8) 30 (M 21 34 (M 38 45 (M0 32 58)))))))))))))))) (b 356 (b 355 (l (M 70 1 (M (-8) 2 (M 8 3 (M 5 8 (M 21 12 (M (-8) 14 (M (-12) 21 (M (-22) 27 (M (-13) 30 (M 33 34 (M 10 45 (M0 13 58))))))))))))) (l (C (-1) (M (-14) 1 (V 2 (N 3 (M (-4) 12 (V 14 (N2 18 (V 21 (M 5 27 (N2 45 (G 58))))))))))))) (b 357 (l (v 54)) (l (C (-1) (v 8)))))) (b 362 (b 360 (b 359 (l (C (-1) (v 36))) (l (C (-1) (v 61)))) (b 361 (l (C (-1) (M (-4) 1 (V 2 (N 3 (N 12 (N 18 (T 27 (G 45))))))))) (l (C (-1) (G 54))))) (b 364 (b 363 (l (V 53 (G 54))) (l (C 1 (N 21 (V 26 (M0 2 59)))))) (b 365 (l (V 11 (N 37 (M0 (-2) 61)))) (b 366 (l (V 21 (N 26 (V 38 (V 40 (M0 (-2) 63)))))) (l (C 1 (N 21 (V 26 (N 38 (N 40 (M0 2 63))))))))))))) (b 384 (b 375 (b 371 (b 369 (b 368 (l (V 21 (N 26 (V 38 (V 40 (V 58 (M0 (-2) 63))))))) (l (V 21 (N 26 (V 39 (N 40 (V 58 (M0 (-2) 59)))))))) (b 370 (l (V 21 (N 26 (M0 (-8) 65)))) (l (N 21 (V 26 (M0 8 65)))))) (b 373 (b 372 (l (M 55 1 (M (-5) 2 (M 5 3 (V 8 (M 16 12 (M (-5) 14 (M 6 18 (M (-6) 21 (M (-18) 27 (M 11 34 (M 8 45 (M0 6 58))))))))))))) (l (C (-1) (M (-19) 1 (V 2 (N 3 (N 8 (M (-5) 12 (V 14 (N2 18 (T 21 (M (-3) 26 (M 4 27 (N2 34 (M (-4) 45 (M0 (-2) 58)))))))))))))))) (b 374 (l (v 45)) (l (v 12))))) (b 379 (b 377 (b 376 (l (v 52)) (l (C (-1) (v 18)))) (b 378 (l (C (-1) (V 1 (v 34)))) (l (v 60)))) (b 381 (b 380 (l (C (-3) (v 3))) (l (C 3 (G 3)))) (b 382 (l (v 18)) (b 383 (l (G 36)) (l (C (-1) (N 1 (N 5 (V 11 (V 18 (T 20 (G 21))))))))))))) (b 392 (b 388 (b 386 (b 385 (l (N 21 (V 26 (V 59 (M0 4 65))))) (l (C (-1) (M (-8) 1 (N 3 (N 4 (V 11 (N2 12 (N 18 (N 21 (N 26 (T 27 (N 34 (N 39 (N2 45 (G 58)))))))))))))))) (b 387 (l (N 0 (N 8 (V 16 (N 17 (T 18 (V 20 (N 21 (V 34 (N 38 (v 60))))))))))) (l (C (-1) (V 16 (N2 17 (V 18 (V 37 (G 53))))))))) (b 390 (b 389 (l (N 0 (N 10 (T 11 (N 17 (M 3 18 (V 20 (N 21 (M (-6) 26 (N 29 (V 34 (T 37 (N 38 (N 45 (N 53 (T 55 (v 60))))))))))))))))) (l (N2 0 (M 4 1 (M 3 5 (V 11 (V 13 (V 16 (M (-6) 17 (V 18 (N 21 (N 29 (G 40))))))))))))) (b 391 (l (C 2 (N 0 (V 1 (N 5 (N 8 (V 13 (V 16 (N 17 (T 18 (V 20 (v 21)))))))))))) (l (C 1 (T 1 (N2 3 (V 8 (V 11 (V 12 (V 18 (M (-3) 21 (V 26 (T 34 (N2 38 (N 40 (v 57))))))))))))))))) (b 396 (b 394 (b 393 (l (V 1 (N 3 (V 4 (v 8))))) (l (C 3 (N 0 (M 3 1 (N 3 (N 10 (T 11 (V 12 (V 16 (N 17 (T 18 (V 20 (N 21 (V 26 (V 34 (N 38 (N 40 (v 60))))))))))))))))))) (b 395 (l (C (-2) (v 4))) (l (C 1 (N 3 (v 4)))))) (b 398 (b 397 (l (N 35 (M0 2 36))) (l (V 21 (N 26 (M0 (-2) 59))))) (b 399 (l (V 21 (N 26 (M0 (-4) 65)))) (b 400 (l (N 21 (V 26 (M0 4 65)))) (l (C 1 (V 17 (N 20 (M0 2 68))))))))))))) (b 468 (b 434 (b 417 (b 409 (b 405 (b 403 (b 402 (l (N 17 (N2 68 (v 69)))) (l (C 1 (N 20 (M0 2 70))))) (b 404 (l (V 69 (M0 (-2) 70))) (l (C 1 (V 17 (V 26 (N 55 (M0 2 71)))))))) (b 407 (b 406 (l (N2 17 (V 69 (M0 (-2) 71)))) (l (M 3 1 (N 2 (V 3 (N 14 (T 18 (T 45 (M0 3 69))))))))) (b 408 (l (C (-1) (M (-5) 1 (V 2 (N 3 (V 14 (N2 18 (N2 45 (M0 (-2) 69))))))))) (l (G 59))))) (b 413 (b 411 (b 410 (l (N 21 (V 26 (M0 2 59)))) (l (N 0 (v 1)))) (b 412 (l (N 21 (V 26 (V 59 (M0 2 65))))) (l (N 3 (V 11 (T 17 (V 18 (N2 21 (V 26 (N 40 (V 59 (G 71)))))))))))) (b 415 (b 414 (l (C (-1) (N 1 (N2 3 (V 8 (T 11 (M (-4) 21 (T 26 (N2 40 (T 59 (M0 (-2) 71))))))))))) (l (N 0 (V 1 (V 4 (N 8 (V 16 (N 17 (T 18 (V 20 (v 21))))))))))) (b 416 (l (C (-1) (N 0 (N 1 (T 11 (V 16 (M (-3) 17 (V 18 (V 20 (N2 21 (V 26 (N 40 (N 45 (V 59 (G 71))))))))))))))) (l (V 7 (M0 (-4) 42))))))) (b 425 (b 421 (b 419 (b 418 (l (C 3 (N 7 (M0 4 42)))) (l (C (-1) (V 7 (M0 (-4) 42))))) (b 420 (l (V 11 (N 37 (M0 (-2) 58)))) (l (C 1 (N 11 (V 37 (M0 2 58))))))) (b 423 (b 422 (l (N2 58 (v 59))) (l (N 11 (V 37 (V 38 (V 41 (V 59 (M0 (-2) 60)))))))) (b 424 (l (V 39 (M0 (-2) 61))) (l (C 1 (N 39 (M0 2 61))))))) (b 429 (b 427 (b 426 (l (N 11 (V 37 (V 38 (V 41 (V 59 (M0 (-2) 61))))))) (l (V 21 (N 26 (M0 (-32) 62))))) (b 428 (l (N 21 (V 26 (M0 32 62)))) (l (V 21 (N 26 (M0 (-64) 63)))))) (b 431 (b 430 (l (C 63 (N 21 (V 26 (M0 64 63))))) (l (C 15 (N 20 (M0 16 67))))) (b 432 (l (M (-16) 67 (v 68))) (b 433 (l (N 17 (V 20 (M0 (-8) 69)))) (l (V 17 (N 20 (M0 8 69)))))))))) (b 451 (b 442 (b 438 (b 436 (b 435 (l (N 17 (V 20 (M0 (-16) 70)))) (l (C 15 (V 17 (N 20 (M0 16 70)))))) (b 437 (l (N2 17 (V 68 (M0 (-16) 70)))) (l (C 15 (V 17 (V 26 (N 55 (M0 16 71)))))))) (b 440 (b 439 (l (N2 17 (V 68 (M0 (-16) 71)))) (l (N 17 (N 26 (N 27 (M0 (-16) 72)))))) (b 441 (l (C 15 (V 17 (V 26 (V 27 (M0 16 72)))))) (l (N2 17 (V 68 (M0 (-16) 72))))))) (b 446 (b 444 (b 443 (l (N 17 (N 26 (V 55 (M0 (-8) 73))))) (l (V 17 (V 26 (N 55 (M0 8 73)))))) (b 445 (l (M 16 1 (N 2 (V 3 (T 8 (M 4 12 (N 14 (V 18 (N 21 (M (-5) 27 (M (-3) 30 (M 4 37 (V 45 (M0 2 59)))))))))))))) (l (M 16 1 (N 2 (V 3 (T 8 (M 4 12 (N 14 (V 18 (N 21 (M (-5) 27 (M (-4) 30 (M 4 37 (V 45 (M0 2 59)))))))))))))))) (b 448 (b 447 (l (M 60 1 (M (-4) 2 (M 4 3 (V 8 (M 17 12 (M (-3) 14 (M 7 18 (N 21 (M (-19) 27 (M (-8) 30 (M 8 37 (V 45 (M0 4 59)))))))))))))) (l (M 265 1 (M (-24) 2 (M 24 3 (M 6 8 (M 74 12 (M (-8) 14 (M 38 18 (M (-3) 21 (M (-92) 27 (M (-56) 30 (M 50 37 (M0 25 59)))))))))))))) (b 449 (l (M 87 1 (M (-6) 2 (M 6 3 (M 25 12 (M (-5) 14 (M 12 18 (N2 21 (M (-28) 27 (M (-9) 30 (M 21 34 (M 8 37 (M 4 45 (M0 4 59)))))))))))))) (b 450 (l (M 74 1 (M (-4) 2 (M 4 3 (M 21 12 (M (-4) 14 (M 11 18 (N2 21 (M (-24) 27 (M (-8) 30 (M 8 37 (M 3 45 (M0 4 59))))))))))))) (l (M 131 1 (M (-10) 2 (M 10 3 (M (-4) 8 (M 38 12 (M (-6) 14 (M 22 18 (N 21 (M (-44) 27 (M (-15) 30 (M 8 37 (M 6 45 (M0 4 59))))))))))))))))))) (b 459 (b 455 (b 453 (b 452 (l (M 234 1 (M (-18) 2 (M 18 3 (M (-8) 8 (M 67 12 (M (-11) 14 (M 38 18 (N 21 (M (-77) 27 (M (-54) 30 (M 58 34 (M 10 37 (M 12 45 (M0 5 59))))))))))))))) (l (M 3789 1 (M (-269) 2 (M 269 3 (M (-155) 8 (M 1089 12 (M (-265) 14 (M 618 18 (M (-71) 21 (M (-1086) 27 (M (-431) 30 (M 3 34 (M 166 37 (M 137 45 (M 83 59 (M0 68 68))))))))))))))))) (b 454 (l (C (-1) (M (-13) 1 (V 2 (N 3 (N2 12 (V 14 (M (-9) 18 (T 21 (M 5 27 (V 30 (N 34 (M (-6) 37 (M (-3) 45 (M (-3) 59 (M0 (-5) 68)))))))))))))))) (l (v 10)))) (b 457 (b 456 (l (v 67)) (l (v 58))) (b 458 (l (C 1 (N2 1 (N 12 (M0 2 13))))) (l (G 42))))) (b 463 (b 461 (b 460 (l (V 5 (M0 (-2) 13))) (l (C 5 (V 40 (G 41))))) (b 462 (l (C 2 (v 61))) (l (C (-3) (V 20 (M0 (-16) 67)))))) (b 465 (b 464 (l (C 1 (N 20 (M0 16 67)))) (l (v 13))) (b 466 (l (v 72)) (b 467 (l (C (-1) (v 62))) (l (G 55))))))))) (b 501 (b 484 (b 476 (b 472 (b 470 (b 469 (l (C (-1) (G 69))) (l (C (-3) (v 17)))) (b 471 (l (G 58)) (l (G 69)))) (b 474 (b 473 (l (C (-1) (v 71))) (l (G 72))) (b 475 (l (C 1 (G 69))) (l (N 11 (V 37 (M0 2 58))))))) (b 480 (b 478 (b 477 (l (C 1 (G 62))) (l (G 63))) (b 479 (l (C (-34) (v 12))) (l (C (-40) (N 40 (v 41)))))) (b 482 (b 481 (l (C 1 (G 42))) (l (C 32 (G 12)))) (b 483 (l (C (-12) (v 58))) (l (C 4 (G 58))))))) (b 492 (b 488 (b 486 (b 485 (l (C 6 (N 0 (N 8 (N2 37 (v 54)))))) (l (N 0 (V 16 (N2 17 (V 18 (V 31 (G 42)))))))) (b 487 (l (N 11 (v 58))) (l (C (-3) (V 1 (V 8 (V 10 (T 11 (N 21 (V 26 (N 40 (M0 31 62)))))))))))) (b 490 (b 489 (l (C (-1) (V 5 (G 13)))) (l (C (-3) (T 1 (V 3 (V 5 (T 8 (N 10 (M 4 11 (N 21 (T 26 (N2 40 (M0 32 62))))))))))))) (b 491 (l (C 1 (V 3 (N 8 (M0 2 42))))) (l (C (-1) (V 5 (N 10 (V 11 (N2 37 (v 45)))))))))) (b 496 (b 494 (b 493 (l (N 11 (V 37 (v 58)))) (l (N 1 (N 3 (V 13 (N2 21 (T 34 (G 38)))))))) (b 495 (l (V 35 (G 36))) (l (C 1 (N 3 (V 8 (T 11 (N 20 (N2 21 (V 26 (N 40 (M 14 67 (v 73))))))))))))) (b 498 (b 497 (l (N 0 (V 1 (V 3 (V 5 (N 10 (V 11 (N 13 (V 16 (N2 17 (V 18 (v 21)))))))))))) (l (C (-1) (N 3 (V 11 (T 17 (V 18 (N2 21 (V 26 (N 40 (M0 16 62))))))))))) (b 499 (l (C (-1) (N 4 (V 11 (T 17 (V 18 (N2 21 (V 26 (N 40 (M0 16 62)))))))))) (b 500 (l (V 3 (N 13 (V 18 (T 20 (V 37 (G 53))))))) (l (C (-1) (N 0 (V 3 (N 5 (V 11 (N 13 (V 16 (M (-3) 17 (T 18 (M 3 20 (V 37 (G 53))))))))))))))))))) (b 518 (b 509 (b 505 (b 503 (b 502 (l (N 0 (V 1 (V 5 (V 6 (G 13)))))) (l (C 16 (N 3 (N2 21 (T 34 (G 38))))))) (b 504 (l (C (-1) (M (-6) 1 (N 3 (N 4 (V 8 (T 11 (N 12 (M (-4) 18 (N2 21 (T 27 (N2 37 (N2 39 (N2 45 (N 58 (N 59 (M (-8) 67 (N2 68 (M0 4 69))))))))))))))))))) (l (N 47 (M0 2 48))))) (b 507 (b 506 (l (V 38 (V 40 (M0 (-2) 57)))) (l (N 38 (N 40 (M0 2 57))))) (b 508 (l (M (-64) 63 (v 64))) (l (V 20 (M0 (-16) 65)))))) (b 513 (b 511 (b 510 (l (N 20 (M0 16 65))) (l (V 17 (M0 (-16) 66)))) (b 512 (l (N 17 (M0 16 66))) (l (M 568 1 (M (-42) 2 (M 42 3 (M 161 12 (M (-26) 14 (M 86 18 (M (-6) 21 (M (-188) 27 (M (-68) 30 (M 68 37 (M 18 45 (M0 34 59))))))))))))))) (b 515 (b 514 (l (M 14 1 (M (-3) 2 (M 3 3 (M 3 12 (M 3 18 (T 26 (M (-4) 27 (M 3 45 (v 64)))))))))) (l (C (-1) (M (-206) 1 (M 25 2 (M (-25) 3 (M (-8) 8 (M (-52) 12 (M (-35) 18 (M (-32) 26 (M 70 27 (M 25 30 (N2 37 (M (-49) 45 (N 59 (M0 (-16) 64)))))))))))))))) (b 516 (l (v 62)) (b 517 (l (C (-1) (G 65))) (l (v 63))))))) (b 526 (b 522 (b 520 (b 519 (l (C (-11) (N 16 (M0 4 20)))) (l (C (-2) (G 63)))) (b 521 (l (C (-1) (v 13))) (l (G 18)))) (b 524 (b 523 (l (C 48 (N 21 (V 26 (M0 64 63))))) (l (C (-1) (v 63)))) (b 525 (l (C (-4) (v 62))) (l (C (-2) (v 63)))))) (b 530 (b 528 (b 527 (l (C (-1) (G 42))) (l (C (-1) (V 1 (G 30))))) (b 529 (l (C (-24) (v 53))) (l (C (-1) (v 57))))) (b 532 (b 531 (l (N 3 (V 8 (V 11 (N 19 (N 21 (G 36))))))) (l (C 13 (G 11)))) (b 533 (l (C 13 (G 8))) (b 534 (l (C (-15) (v 8))) (l (N 38 (M0 2 60))))))))))))) (b 802 (b 668 (b 601 (b 568 (b 551 (b 543 (b 539 (b 537 (b 536 (l (C (-14) (v 4))) (l (C 7 (G 4)))) (b 538 (l (C (-9) (v 8))) (l (C (-10) (v 8))))) (b 541 (b 540 (l (C 9 (G 4))) (l (C (-11) (v 8)))) (b 542 (l (C (-12) (v 8))) (l (C 11 (G 11)))))) (b 547 (b 545 (b 544 (l (C (-12) (v 4))) (l (C (-13) (v 8)))) (b 546 (l (C (-8) (v 8))) (l (C (-16) (v 8))))) (b 549 (b 548 (l (C (-16) (v 4))) (l (C (-51) (v 53)))) (b 550 (l (C (-8) (V 3 (N 8 (N 11 (V 19 (V 21 (v 36)))))))) (l (V 47 (M0 (-2) 48))))))) (b 559 (b 555 (b 553 (b 552 (l (C 41 (G 12))) (l (C (-18) (v 8)))) (b 554 (l (C (-18) (v 4))) (l (C 43 (G 53))))) (b 557 (b 556 (l (C (-1) (G 8))) (l (C (-21) (v 11)))) (b 558 (l (C 65 (G 53))) (l (M 3 0 (M (-3) 1 (V 3 (M0 (-2) 51)))))))) (b 563 (b 561 (b 560 (l (C (-2) (V 7 (M0 (-4) 42)))) (l (C (-3) (V 1 (N 11 (V 21 (V 45 (v 48)))))))) (b 562 (l (C (-20) (v 4))) (l (C 18 (G 4))))) (b 565 (b 564 (l (C 56 (G 53))) (l (C 18 (G 8)))) (b 566 (l (C 53 (G 53))) (b 567 (l (C 52 (G 53))) (l (C 70 (V 5 (M0 (-2) 10)))))))))) (b 584 (b 576 (b 572 (b 570 (b 569 (l (C 59 (V 5 (M0 (-2) 10)))) (l (C (-21) (V 1 (V 3 (T 21 (G 22))))))) (b 571 (l (C 42 (G 53))) (l (C 16 (N 3 (V 8 (V 11 (N 19 (N 21 (G 36)))))))))) (b 574 (b 573 (l (C (-39) (v 53))) (l (C 19 (G 8)))) (b 575 (l (C 18 (N 0 (V 1 (N 3 (V 5 (M0 (-2) 19))))))) (l (C (-21) (v 27)))))) (b 580 (b 578 (b 577 (l (C (-1) (v 66))) (l (M 3 1 (V 3 (T 5 (N 7 (V 8 (N 10 (V 11 (V 18 (V 21 (N 25 (v 31))))))))))))) (b 579 (l (T 1 (V 12 (N 13 (N 21 (V 26 (N 38 (N 51 (V 52 (M0 11 62)))))))))) (l (V 0 (V 12 (N 13 (N2 21 (V 26 (V 34 (N 38 (N2 51 (V 52 (M0 22 62))))))))))))) (b 582 (b 581 (l (C (-1) (M (-103) 1 (M 12 2 (M (-12) 3 (N 4 (M (-4) 8 (M (-26) 12 (M (-18) 18 (N 20 (M (-16) 26 (M 35 27 (M 12 30 (N2 37 (M (-24) 45 (N 58 (M0 (-8) 64))))))))))))))))) (l (N 0 (N 3 (V 4 (V 8 (V 9 (N2 37 (M0 (-2) 42))))))))) (b 583 (l (C (-5) (V 18 (v 32)))) (l (C (-6) (V 18 (v 32)))))))) (b 592 (b 588 (b 586 (b 585 (l (C (-7) (V 18 (v 32)))) (l (C (-8) (V 18 (v 32))))) (b 587 (l (C (-10) (N 0 (M (-12) 1 (V 2 (N2 3 (N 4 (V 5 (V 9 (M (-3) 12 (M (-3) 13 (N2 18 (N 20 (V 22 (N2 26 (M 5 27 (V 30 (V 32 (N 35 (M (-3) 37 (N2 42 (M (-3) 45 (M (-9) 63 (G 64)))))))))))))))))))))))) (l (C 8 (N 0 (V 1 (N 3 (V 5 (V 8 (V 9 (M (-3) 13 (V 18 (V 22 (N 30 (V 32 (N 35 (N 37 (M0 (-3) 42)))))))))))))))))) (b 590 (b 589 (l (C 25 (N2 0 (V 1 (N 3 (V 11 (N 13 (V 18 (V 32 (G 35)))))))))) (l (N 0 (V 1 (N 3 (V 4 (V 5 (N2 13 (V 22 (N 30 (G 35))))))))))) (b 591 (l (C 3 (N 8 (V 18 (v 32))))) (l (V 8 (N 10 (V 13 (V 22 (N 30 (M0 (-2) 42)))))))))) (b 596 (b 594 (b 593 (l (N 3 (V 4 (V 8 (M0 (-2) 42))))) (l (C 1 (N 0 (N 3 (N 7 (V 8 (V 10 (N 13 (N 35 (G 48))))))))))) (b 595 (l (C 26 (N 0 (N 7 (V 8 (V 11 (N 13 (V 18 (V 32 (N 48 (V 52 (G 53)))))))))))) (l (C (-18) (N 0 (V 1 (v 52))))))) (b 598 (b 597 (l (C (-9) (N2 0 (V 1 (N 5 (V 13 (V 18 (N 30 (N 42 (v 52)))))))))) (l (N2 0 (T 1 (N 3 (V 8 (N 30 (N2 42 (v 51))))))))) (b 599 (l (C 21 (N 0 (N 7 (V 8 (V 11 (N 13 (V 18 (V 32 (N 48 (V 52 (G 53)))))))))))) (b 600 (l (V 4 (N 5 (N 8 (V 13 (T 18 (T 20 (N 30 (v 32))))))))) (l (N 5 (V 13 (T 18 (T 20 (N 30 (V 32 (M0 (-2) 42))))))))))))))) (b 634 (b 617 (b 609 (b 605 (b 603 (b 602 (l (N 4 (V 8 (M0 (-2) 42)))) (l (C 9 (N 8 (V 18 (v 32)))))) (b 604 (l (C 1 (N 5 (T 8 (N 10 (V 11 (T 13 (M0 (-3) 42)))))))) (l (N 5 (T 8 (N 10 (T 11 (V 13 (M0 (-2) 42))))))))) (b 607 (b 606 (l (C (-1) (N 5 (V 8 (V 11 (G 42)))))) (l (C (-1) (N 0 (M (-102) 1 (M 12 2 (M (-13) 3 (N 5 (M (-4) 8 (V 10 (M (-26) 12 (M (-17) 18 (V 20 (M (-16) 26 (M 35 27 (M 12 30 (N 35 (M (-25) 45 (N 58 (M0 (-8) 64)))))))))))))))))))) (b 608 (l (C (-1) (N 0 (V 1 (N 8 (V 10 (N 11 (N 13 (V 18 (V 21 (V 32 (G 35)))))))))))) (l (C (-1) (N2 0 (T 1 (N 4 (N 30 (v 51)))))))))) (b 613 (b 611 (b 610 (l (C 2 (N 0 (N 3 (V 4 (N 7 (V 8 (V 9 (N2 37 (M0 2 42)))))))))) (l (C (-1) (N 1 (N 8 (T 18 (T 20 (N2 21 (V 26 (V 32 (T 34 (N 38 (M 22 62 (M0 10 65)))))))))))))) (b 612 (l (C (-21) (M (-4) 1 (N 4 (N 12 (M (-3) 20 (N 21 (V 27 (V 32 (N 37 (M 32 62 (M (-20) 63 (M0 10 65))))))))))))) (l (C (-1) (V 4 (N 8 (T 18 (M 3 20 (N 21 (V 26 (N 30 (V 32 (V 34 (N 38 (M 11 62 (M0 5 65)))))))))))))))) (b 615 (b 614 (l (C (-11) (V 18 (V 20 (N 30 (V 32 (G 42))))))) (l (C 22 (N 0 (N 10 (V 13 (v 22))))))) (b 616 (l (V 21 (N 26 (M0 (-64) 62)))) (l (N 21 (V 26 (M0 64 62)))))))) (b 625 (b 621 (b 619 (b 618 (l (C (-1) (M (-138) 1 (M 17 2 (M (-17) 3 (V 8 (M (-35) 12 (M (-34) 18 (N 21 (M 67 27 (M 21 30 (N 34 (M0 (-32) 45))))))))))))) (l (G 62))) (b 620 (l (C (-1) (v 42))) (l (C (-1) (G 62))))) (b 623 (b 622 (l (C (-1) (M (-3) 0 (M 3 1 (N 3 (M0 2 51)))))) (l (C (-1) (V 39 (G 57))))) (b 624 (l (C (-1) (V 57 (M0 32 62)))) (l (C 35 (M 53 0 (M (-13) 1 (M 37 3 (M 21 8 (M 21 10 (M 37 11 (M 13 13 (M 53 16 (M 37 17 (M 42 18 (M (-13) 19 (M 26 20 (M 37 21 (M 15 26 (M 37 27 (M 37 35 (M 37 38 (M (-8) 40 (M (-114) 52 (M 59 53 (M 37 55 (M 37 56 (M (-13) 57 (M0 32 62))))))))))))))))))))))))))))) (b 629 (b 627 (b 626 (l (C (-1) (N 1 (N 18 (G 21))))) (l (C (-1) (N 11 (V 57 (M0 32 62)))))) (b 628 (l (V 18 (V 45 (M0 (-2) 46)))) (l (N 18 (N 45 (M0 2 46)))))) (b 631 (b 630 (l (V 21 (N 26 (M0 (-8) 62)))) (l (N 21 (V 26 (M0 8 62))))) (b 632 (l (C 15 (N 21 (V 26 (M0 16 63))))) (b 633 (l (M (-16) 63 (v 64))) (l (V 20 (M0 (-4) 65))))))))) (b 651 (b 642 (b 638 (b 636 (b 635 (l (N 20 (M0 4 65))) (l (M 8 1 (N 2 (V 3 (V 8 (T 12 (N 18 (T 26 (N 27 (V 45 (v 64)))))))))))) (b 637 (l (C (-1) (M (-11) 1 (V 2 (N 3 (N 8 (N2 12 (N2 26 (T 27 (N2 45 (G 64))))))))))) (l (v 46)))) (b 640 (b 639 (l (G 65)) (l (C (-4) (v 46)))) (b 641 (l (C (-3) (v 46))) (l (C 5 (V 39 (G 41))))))) (b 646 (b 644 (b 643 (l (C 3 (G 62))) (l (v 65))) (b 645 (l (C (-1) (v 22))) (l (C (-4) (v 4))))) (b 648 (b 647 (l (C (-10) (V 53 (G 54)))) (l (v 42))) (b 649 (l (v 41)) (b 650 (l (C 17 (M 6 0 (M 6 1 (M 9 2 (N2 3 (M (-30) 5 (M (-8) 7 (N 8 (M (-12) 9 (M 11 10 (M (-4) 11 (M 41 12 (M (-52) 13 (M 23 14 (M 6 16 (M 22 17 (M (-3) 18 (M (-12) 20 (M 11 21 (M 17 26 (M (-9) 27 (M 21 34 (M 18 37 (M (-7) 38 (M 22 39 (M (-7) 41 (M (-6) 45 (M 32 46 (M (-5) 55 (M 13 56 (M (-7) 57 (M 19 62 (M 34 63 (M0 5 64))))))))))))))))))))))))))))))))))) (l (C (-1) (N 4 (v 13))))))))) (b 659 (b 655 (b 653 (b 652 (l (C (-1) (N 22 (v 54)))) (l (C (-1) (N 4 (v 22))))) (b 654 (l (C 3 (N 20 (M0 4 67)))) (l (M (-4) 67 (v 68))))) (b 657 (b 656 (l (N 17 (V 20 (M0 (-2) 69)))) (l (V 17 (N 20 (M0 2 69))))) (b 658 (l (C 3 (V 17 (N 20 (M0 4 70))))) (l (N2 17 (V 68 (M0 (-4) 70))))))) (b 663 (b 661 (b 660 (l (C 3 (V 17 (V 26 (N 55 (M0 4 71)))))) (l (N2 17 (V 68 (M0 (-4) 71))))) (b 662 (l (M 4 1 (N 2 (V 3 (V 8 (V 12 (N2 27 (T 37 (V 59 (v 68)))))))))) (l (C (-1) (M (-4) 1 (V 2 (N 3 (N 12 (N2 18 (T 27 (N2 37 (N 59 (M0 (-2) 68))))))))))))) (b 665 (b 664 (l (C (-2) (v 69))) (l (C (-3) (v 18)))) (b 666 (l (C (-2) (v 18))) (b 667 (l (C (-3) (v 62))) (l (C (-7) (V 5 (N 10 (v 13))))))))))))) (b 735 (b 701 (b 684 (b 676 (b 672 (b 670 (b 669 (l (C (-1) (N 35 (M0 2 36)))) (l (C 1 (G 38)))) (b 671 (l (C 1 (V 17 (V 26 (N 55 (M0 4 71)))))) (l (C (-1) (G 71))))) (b 674 (b 673 (l (C (-4) (v 57))) (l (C (-84) (M 299 1 (M (-22) 2 (M 22 3 (M 13 8 (M 83 12 (M (-15) 14 (M 27 18 (M (-8) 21 (V 26 (M (-93) 27 (M (-48) 30 (M 48 37 (M 5 45 (M0 24 59))))))))))))))))) (b 675 (l (C (-5) (V 13 (G 22)))) (l (C 1 (G 36)))))) (b 680 (b 678 (b 677 (l (C (-3) (v 57))) (l (C (-1) (N 0 (N 11 (N 17 (V 18 (V 20 (N 21 (V 26 (N 35 (T 36 (V 37 (N 40 (V 58 (M0 6 62)))))))))))))))) (b 679 (l (C (-1) (N 1 (N 4 (N 13 (N 18 (V 27 (N 37 (N 58 (G 68)))))))))) (l (C (-4) (N 0 (N 3 (N 4 (N 18 (V 27 (N 36 (N 37 (N 58 (G 68))))))))))))) (b 682 (b 681 (l (C (-1) (N 35 (v 36)))) (l (C (-1) (N 0 (V 11 (V 16 (N2 17 (V 18 (N2 21 (V 26 (N 40 (M0 4 62)))))))))))) (b 683 (l (M 50 1 (N 2 (M 3 3 (T 8 (M 15 12 (M 6 18 (M (-20) 27 (M0 (-2) 30))))))))) (l (v 48)))))) (b 692 (b 688 (b 686 (b 685 (l (C 1 (N 21 (N 26 (M0 2 50))))) (l (N2 50 (v 51)))) (b 687 (l (V 38 (M0 (-2) 54))) (l (V 11 (N 37 (M0 (-2) 57)))))) (b 690 (b 689 (l (N 11 (V 37 (M0 2 57)))) (l (N 38 (M0 2 54)))) (b 691 (l (M 4 1 (N2 2 (V 3 (V 12 (G 27)))))) (l (M 46 1 (M 6 3 (V 8 (M 11 12 (M 3 27 (M (-13) 30 (M 20 34 (M0 10 51)))))))))))) (b 696 (b 694 (b 693 (l (C (-1) (M (-7) 1 (V 2 (N 3 (N2 12 (V 27 (G 51)))))))) (l (G 57))) (b 695 (l (C (-2) (M 4 1 (N2 2 (V 3 (V 12 (G 27))))))) (l (v 19)))) (b 698 (b 697 (l (C 1 (v 50))) (l (C 1 (N 0 (M 3 1 (N 3 (V 4 (V 12 (N 21 (T 34 (N 38 (v 50)))))))))))) (b 699 (l (N 0 (N 3 (V 8 (V 11 (N 13 (N 21 (V 26 (N 40 (G 50)))))))))) (b 700 (l (C (-1) (N 1 (N 3 (N 4 (V 8 (V 11 (N 13 (N2 21 (V 26 (N 40 (N 50 (v 57))))))))))))) (l (M (-3) 1 (N 3 (N 9 (N 12 (V 16 (V 18 (N 21 (N 39 (N 50 (v 57))))))))))))))))) (b 718 (b 709 (b 705 (b 703 (b 702 (l (T 1 (N2 3 (V 4 (N 9 (V 11 (V 12 (V 16 (V 18 (M (-3) 21 (V 26 (V 31 (T 34 (N 38 (G 40))))))))))))))) (l (V 1 (N 3 (V 4 (V 8 (v 9))))))) (b 704 (l (N 0 (M 5 1 (N 3 (T 5 (V 11 (V 12 (N2 17 (V 18 (N 21 (N 26 (N 29 (V 34 (N 36 (N 38 (N 40 (v 54))))))))))))))))) (l (C (-1) (N 0 (N 8 (V 16 (V 18 (M (-3) 37 (v 49)))))))))) (b 707 (b 706 (l (C (-1) (N 0 (V 1 (V 3 (N 4 (V 11 (V 16 (V 18 (V 21 (M0 (-2) 37))))))))))) (l (C (-1) (N 0 (T 1 (N 3 (N 4 (V 11 (V 12 (V 16 (V 18 (M (-3) 21 (V 26 (T 34 (N2 37 (N 38 (G 40))))))))))))))))) (b 708 (l (C (-1) (M (-3) 1 (N 3 (N 4 (V 8 (N 12 (N 21 (V 37 (N 39 (N 48 (V 49 (N 50 (v 57)))))))))))))) (l (V 11 (N 37 (M0 (-2) 50))))))) (b 713 (b 711 (b 710 (l (N 11 (V 37 (M0 2 50)))) (l (V 21 (N 26 (M0 (-4) 51))))) (b 712 (l (N 21 (V 26 (M0 4 51)))) (l (V 38 (M0 (-2) 52))))) (b 715 (b 714 (l (N 38 (M0 2 52))) (l (V 39 (M0 (-2) 53)))) (b 716 (l (N 39 (M0 2 53))) (b 717 (l (V 40 (M0 (-2) 54))) (l (N 40 (M0 2 54)))))))) (b 726 (b 722 (b 720 (b 719 (l (V 41 (M0 (-2) 55))) (l (N 41 (M0 2 55)))) (b 721 (l (V 11 (N 37 (M0 (-4) 56)))) (l (C 3 (N 11 (V 37 (M0 4 56))))))) (b 724 (b 723 (l (M (-4) 56 (v 57))) (l (C 1 (N 52 (N 54 (M0 2 58)))))) (b 725 (l (V 21 (N 26 (M0 (-2) 60)))) (l (C 1 (N 21 (V 26 (M0 2 60)))))))) (b 730 (b 728 (b 727 (l (C 1 (N 60 (M0 2 61)))) (l (V 52 (V 54 (N2 58 (v 59)))))) (b 729 (l (V 50 (M0 (-2) 63))) (l (C 1 (N 50 (M0 2 63)))))) (b 732 (b 731 (l (V 52 (V 53 (V 59 (M0 (-2) 62))))) (l (V 50 (V 53 (N 55 (V 59 (M0 (-2) 63))))))) (b 733 (l (V 53 (M0 (-2) 64))) (b 734 (l (C 1 (N 53 (M0 2 64)))) (l (V 52 (V 53 (V 59 (M0 (-2) 64)))))))))))) (b 768 (b 751 (b 743 (b 739 (b 737 (b 736 (l (V 52 (V 54 (V 60 (M0 (-2) 65))))) (l (C 1 (N 52 (N 54 (N 60 (M0 2 65))))))) (b 738 (l (V 52 (V 54 (V 59 (V 60 (M0 (-2) 65)))))) (l (V 53 (N 54 (V 59 (V 60 (M0 (-2) 61)))))))) (b 741 (b 740 (l (V 50 (V 52 (V 53 (M0 (-2) 66))))) (l (C 1 (N 50 (N 52 (N 53 (M0 2 66))))))) (b 742 (l (V 50 (V 52 (V 53 (V 59 (M0 (-2) 66)))))) (l (V 50 (V 53 (N 54 (V 59 (M0 (-2) 63))))))))) (b 747 (b 745 (b 744 (l (M 148 1 (M (-8) 2 (M 20 3 (M (-20) 8 (M 46 12 (M (-28) 14 (M 40 18 (M (-8) 21 (M (-20) 27 (M 16 34 (M 74 37 (M 37 57 (M0 16 59)))))))))))))) (l (M 49 1 (M (-11) 2 (M 6 3 (M 7 8 (M 12 12 (N 18 (N 21 (T 26 (M (-17) 27 (N2 30 (T 34 (M 22 37 (M 11 57 (M0 2 59)))))))))))))))) (b 746 (l (M 138 1 (M (-7) 2 (M 21 3 (M (-51) 8 (M 23 12 (M (-17) 14 (M 90 18 (M (-72) 30 (M 161 37 (M0 10 57))))))))))) (l (C (-1) (M (-13) 1 (M (-5) 2 (M 4 8 (M (-3) 12 (T 14 (M (-7) 18 (V 21 (M 8 30 (N2 34 (N2 37 (N 57 (M0 (-2) 59)))))))))))))))) (b 749 (b 748 (l (N 50 (M0 2 63))) (l (v 56))) (b 750 (l (v 22)) (l (C (-1) (G 12))))))) (b 759 (b 755 (b 753 (b 752 (l (C (-1) (v 51))) (l (C (-1) (v 54)))) (b 754 (l (C (-1) (V 53 (M0 (-2) 64)))) (l (C (-1) (v 21))))) (b 757 (b 756 (l (G 64)) (l (C 1 (G 51)))) (b 758 (l (C (-2) (V 11 (N 37 (M0 (-4) 56))))) (l (C 1 (v 58)))))) (b 763 (b 761 (b 760 (l (C 2 (N 11 (V 37 (M0 4 56))))) (l (C 2 (G 65)))) (b 762 (l (C (-4) (N 50 (N 53 (V 55 (N 59 (M0 2 63))))))) (l (N 50 (N 52 (N 53 (M0 2 66))))))) (b 765 (b 764 (l (C (-2) (v 66))) (l (C 1 (N2 51 (N 53 (V 55 (M0 2 56))))))) (b 766 (l (C (-1) (G 50))) (b 767 (l (C (-1) (N 18 (v 37)))) (l (C (-1) (N 1 (G 26)))))))))) (b 785 (b 776 (b 772 (b 770 (b 769 (l (C (-1) (G 52))) (l (V 56 (G 63)))) (b 771 (l (C (-1) (V 5 (G 18)))) (l (C 1 (N 50 (M0 2 56)))))) (b 774 (b 773 (l (C (-1) (G 64))) (l (C (-1) (v 55)))) (b 775 (l (C (-1) (N 4 (v 12)))) (l (G 50))))) (b 780 (b 778 (b 777 (l (C (-1) (V 18 (M0 2 50)))) (l (N2 51 (N 53 (v 55))))) (b 779 (l (C (-1) (V 1 (V 3 (N 13 (T 21 (N2 34 (M0 2 53)))))))) (l (C (-4) (v 60))))) (b 782 (b 781 (l (C 1 (G 50))) (l (C (-3) (v 13)))) (b 783 (l (G 13)) (b 784 (l (C (-1) (N 3 (N2 21 (M0 2 34))))) (l (M 6 1 (T 12 (N 14 (N 21 (N 27 (V 34 (v 58))))))))))))) (b 793 (b 789 (b 787 (b 786 (l (C (-1) (M (-14) 1 (V 2 (N 3 (M (-4) 12 (V 14 (N 18 (M 4 27 (M 4 30 (N 45 (G 58)))))))))))) (l (C (-1) (N 26 (G 27))))) (b 788 (l (V 21 (N 26 (M0 (-16) 62)))) (l (N 21 (V 26 (M0 16 62)))))) (b 791 (b 790 (l (V 21 (N 26 (M0 (-32) 63)))) (l (C 31 (N 21 (V 26 (M0 32 63)))))) (b 792 (l (M (-32) 63 (v 64))) (l (V 20 (M0 (-2) 65)))))) (b 797 (b 795 (b 794 (l (N 20 (M0 2 65))) (l (M 299 1 (M (-22) 2 (M 22 3 (M 13 8 (M 83 12 (M (-15) 14 (M 27 18 (M (-8) 21 (V 26 (M (-93) 27 (M (-48) 30 (M 48 37 (M 5 45 (M0 24 59)))))))))))))))) (b 796 (l (M 2076 1 (M (-159) 2 (M 159 3 (M (-85) 8 (M 597 12 (M (-107) 14 (M 307 18 (N 21 (M 45 26 (M (-607) 27 (M (-290) 30 (M 38 37 (M 99 45 (M 19 59 (M0 20 64)))))))))))))))) (l (C (-1) (M (-132) 1 (M 12 2 (M (-12) 3 (M (-4) 8 (M (-30) 12 (M (-24) 18 (T 21 (M (-6) 26 (M 44 27 (M 34 30 (M (-24) 37 (M (-8) 45 (M (-12) 59 (M0 (-3) 64)))))))))))))))))) (b 799 (b 798 (l (C (-1) (G 63))) (l (C 1 (v 63)))) (b 800 (l (v 61)) (b 801 (l (G 19)) (l (C (-2) (v 39)))))))))))) (b 936 (b 869 (b 835 (b 818 (b 810 (b 806 (b 804 (b 803 (l (C (-4) (v 39))) (l (C 15 (M (-3) 1 (N 12 (G 26)))))) (b 805 (l (C (-1) (v 58))) (l (C (-2) (V 1 (T 17 (v 18))))))) (b 808 (b 807 (l (C (-15) (v 27))) (l (M (-3) 1 (N 12 (G 26))))) (b 809 (l (C (-3) (V 1 (v 7)))) (l (C (-2) (v 62)))))) (b 814 (b 812 (b 811 (l (C (-24) (v 27))) (l (C 2 (G 58)))) (b 813 (l (C 20 (G 20))) (l (C (-2) (M 3 1 (V 12 (v 26))))))) (b 816 (b 815 (l (C 28 (N 21 (V 26 (M0 32 63))))) (l (C 29 (N 21 (V 26 (M0 32 63)))))) (b 817 (l (C (-81) (v 5))) (l (C (-28) (V 21 (N 26 (M0 (-32) 63))))))))) (b 826 (b 822 (b 820 (b 819 (l (C 26 (N 21 (V 26 (M0 32 63))))) (l (C 25 (N 21 (V 26 (M0 32 63)))))) (b 821 (l (C 76 (N 5 (V 10 (G 13))))) (l (C 17 (G 20))))) (b 824 (b 823 (l (C (-23) (V 21 (N 26 (M0 (-32) 63))))) (l (C (-18) (N 9 (M0 4 11))))) (b 825 (l (C 77 (V 16 (M0 (-4) 20)))) (l (C 2 (N 7 (M0 4 42))))))) (b 830 (b 828 (b 827 (l (C (-3) (V 1 (T 17 (v 18))))) (l (C 23 (N 21 (V 26 (M0 32 63)))))) (b 829 (l (C (-17) (V 17 (V 21 (G 55))))) (l (C 31 (N 5 (V 10 (G 13))))))) (b 832 (b 831 (l (C (-16) (N 40 (v 41)))) (l (C 1 (N 0 (V 1 (N 3 (V 5 (M0 (-2) 19)))))))) (b 833 (l (C 1 (G 58))) (b 834 (l (C (-15) (V 5 (N 10 (v 13))))) (l (C (-3) (v 20))))))))) (b 852 (b 843 (b 839 (b 837 (b 836 (l (C 12 (N 5 (V 10 (G 13))))) (l (C 8 (G 19)))) (b 838 (l (C (-3) (v 65))) (l (C (-16) (v 27))))) (b 841 (b 840 (l (C 9 (M (-16) 1 (V 2 (N 3 (N2 8 (M (-4) 12 (V 14 (N 18 (V 21 (M 5 27 (M 4 30 (M (-4) 37 (N 45 (M0 (-2) 59))))))))))))))) (l (C (-3) (V 53 (G 54))))) (b 842 (l (C 15 (G 20))) (l (C 4 (N 53 (v 54))))))) (b 847 (b 845 (b 844 (l (C (-24) (v 5))) (l (C 42 (M (-131) 1 (M 10 2 (M (-10) 3 (M 4 8 (M (-38) 12 (M 6 14 (M (-22) 18 (V 21 (M 44 27 (M 15 30 (M (-8) 37 (M (-6) 45 (M0 (-4) 59)))))))))))))))) (b 846 (l (C (-4) (v 19))) (l (C (-22) (V 13 (G 22)))))) (b 849 (b 848 (l (N 57 (M0 (-8) 62))) (l (M (-3) 13 (T 21 (N 26 (M0 2 57)))))) (b 850 (l (V 13 (M0 (-4) 65))) (b 851 (l (C (-1) (N 21 (M0 (-2) 65)))) (l (T 11 (M (-3) 13 (T 18 (M0 2 57)))))))))) (b 860 (b 856 (b 854 (b 853 (l (C (-1) (V 10 (M (-3) 13 (M0 2 57))))) (l (C 1 (N 62 (M0 2 63))))) (b 855 (l (C 40 (N 11 (v 21)))) (l (C (-20) (v 20))))) (b 858 (b 857 (l (C (-1) (V 3 (M (-3) 13 (T 21 (N 26 (v 38))))))) (l (C (-1) (V 18 (G 42))))) (b 859 (l (C (-17) (V 11 (T 13 (N 18 (G 57)))))) (l (C 151 (N 2 (M 3 8 (T 11 (M 4 12 (M (-32) 13 (N 14 (V 18 (M (-13) 21 (M (-4) 30 (M 4 37 (V 45 (T 59 (M0 10 65)))))))))))))))))) (b 864 (b 862 (b 861 (l (C (-32) (V 8 (T 11 (V 14 (M0 (-4) 65)))))) (l (C (-32) (N 12 (M 6 13 (M0 (-4) 65)))))) (b 863 (l (C 7 (T 4 (M 3 8 (T 11 (M (-8) 13 (T 18 (M 4 58 (M0 18 65))))))))) (l (C 3 (V 4 (T 8 (V 11 (M (-4) 13 (T 58 (M0 9 65)))))))))) (b 866 (b 865 (l (C 1 (N 8 (M0 2 42)))) (l (C (-6) (N2 18 (N2 37 (v 53)))))) (b 867 (l (C 8 (V 4 (N 11 (N 18 (G 65)))))) (b 868 (l (C 18 (V 3 (N2 11 (N2 18 (M0 (-2) 65)))))) (l (C 9 (V 4 (N 11 (N 18 (G 65))))))))))))) (b 902 (b 885 (b 877 (b 873 (b 871 (b 870 (l (C (-1) (V 4 (N2 18 (N2 37 (M0 2 42)))))) (l (C 8 (N 11 (V 18 (T 37 (M0 (-2) 42))))))) (b 872 (l (C (-4) (v 58))) (l (C (-1) (V 0 (G 1)))))) (b 875 (b 874 (l (C (-12) (N2 1 (M 4 20 (v 21))))) (l (C (-7) (N 1 (M0 2 20))))) (b 876 (l (C 7 (N 13 (v 65)))) (l (C 51 (M 12 4 (M 122 11 (M 15 12 (M (-132) 13 (M 122 18 (M (-103) 21 (M 10 55 (M0 6 59))))))))))))) (b 881 (b 879 (b 878 (l (C (-99) (M (-12) 4 (M (-120) 11 (M (-15) 12 (M 132 13 (M (-120) 18 (M 102 21 (M (-10) 55 (M0 (-6) 59)))))))))) (l (C (-146) (M (-6) 4 (M (-58) 11 (M (-8) 12 (M 69 13 (M (-58) 18 (M 51 21 (M (-5) 55 (M0 (-3) 59))))))))))) (b 880 (l (C 1 (N2 21 (N 38 (M0 2 51))))) (l (T 21 (V 39 (N2 51 (v 52))))))) (b 883 (b 882 (l (C 1 (V 11 (N2 21 (N 37 (N 39 (M0 2 53))))))) (l (N 11 (T 21 (V 37 (V 39 (V 52 (M0 (-2) 53)))))))) (b 884 (l (M 5 1 (V 12 (N 14 (V 37 (v 52)))))) (l (M 5 1 (N 2 (V 8 (V 12 (N 14 (N2 18 (v 52)))))))))))) (b 893 (b 889 (b 887 (b 886 (l (C (-1) (M (-5) 1 (N 12 (V 14 (V 30 (G 52))))))) (l (V 11 (N 37 (V 38 (V 39 (M0 (-2) 64))))))) (b 888 (l (C 1 (N 11 (V 37 (N 38 (N 39 (M0 2 64))))))) (l (V 11 (N 37 (V 38 (V 39 (V 58 (M0 (-2) 64))))))))) (b 891 (b 890 (l (V 11 (N 37 (V 39 (N 40 (V 58 (M0 (-2) 61))))))) (l (V 21 (N 26 (M0 (-32) 65))))) (b 892 (l (N 21 (V 26 (M0 32 65)))) (l (V 20 (M0 (-4) 68)))))) (b 897 (b 895 (b 894 (l (N 20 (M0 4 68))) (l (M 49 1 (M (-7) 2 (M 7 3 (M 3 8 (M 14 12 (M (-5) 14 (M 6 18 (M (-8) 21 (M (-19) 27 (M 6 34 (M 12 45 (M0 8 58)))))))))))))) (b 896 (l (C (-1) (M (-12) 1 (N 8 (M (-3) 12 (V 14 (N 18 (T 21 (N2 26 (T 27 (N2 34 (M (-3) 45 (M0 (-2) 58))))))))))))) (l (C (-1) (G 61))))) (b 899 (b 898 (l (C (-1) (G 23))) (l (C (-10) (v 20)))) (b 900 (l (C (-1) (G 57))) (b 901 (l (v 25)) (l (C (-1) (M (-4) 3 (V 11 (N2 18 (M (-4) 20 (M (-7) 21 (N2 26 (M 5 34 (M (-3) 38 (N 39 (G 58)))))))))))))))))) (b 919 (b 910 (b 906 (b 904 (b 903 (l (C (-1) (V 19 (N2 25 (M (-3) 26 (V 29 (v 41))))))) (l (C (-1) (V 12 (N 27 (V 41 (v 55))))))) (b 905 (l (C (-1) (V 18 (v 21)))) (l (C (-1) (V 11 (M (-7) 21 (M 5 34 (M (-4) 39 (N2 55 (N 58 (M0 (-8) 68))))))))))) (b 908 (b 907 (l (C (-2) (M (-3) 3 (N 11 (M (-4) 18 (M (-5) 21 (N 26 (M 5 34 (M (-3) 37 (M (-3) 39 (N2 55 (N 58 (M0 (-8) 68))))))))))))) (l (C 2 (M (-6) 1 (N 11 (M (-5) 21 (N 26 (M 5 34 (V 37 (M (-3) 39 (N2 55 (N 58 (M0 (-8) 68))))))))))))) (b 909 (l (C (-1) (N 11 (N 18 (M 3 21 (N2 34 (v 38))))))) (l (C (-2) (V 20 (N 21 (G 60)))))))) (b 914 (b 912 (b 911 (l (C 1 (N 3 (V 11 (V 18 (N 21 (M0 (-8) 68))))))) (l (C (-1) (V 38 (M0 (-2) 60))))) (b 913 (l (C 1 (N2 3 (N 14 (N2 21 (N2 55 (M0 (-8) 68))))))) (l (C (-2) (T 3 (V 18 (N 45 (T 55 (M0 32 68))))))))) (b 916 (b 915 (l (C (-1) (M (-6) 3 (M (-3) 18 (M (-6) 21 (M 5 34 (M (-5) 55 (M (-6) 60 (M0 (-36) 68))))))))) (l (C (-3) (N 3 (M (-4) 21 (M 4 34 (M (-4) 60 (M0 16 68)))))))) (b 917 (l (C (-2) (N 21 (V 34 (N 60 (M0 4 68)))))) (b 918 (l (C (-1) (V 11 (N 37 (V 38 (M0 (-2) 64)))))) (l (T 11 (N 34 (N2 37 (V 64 (M0 (-48) 65))))))))))) (b 927 (b 923 (b 921 (b 920 (l (C (-1) (M (-3) 11 (M (-3) 21 (M 5 34 (M 3 37 (M (-3) 38 (M (-4) 55 (G 58))))))))) (l (C 1 (T 11 (M 3 21 (M (-5) 34 (N2 37 (M 3 38 (M 4 55 (M0 2 61)))))))))) (b 922 (l (C (-4) (M (-7) 11 (M (-12) 21 (M 20 34 (M 7 37 (M (-13) 38 (M (-16) 55 (T 60 (M0 (-10) 61)))))))))) (l (C (-37) (M (-63) 11 (M (-108) 21 (M 180 34 (M 63 37 (M (-116) 38 (M (-144) 55 (M 16 60 (M0 (-90) 61)))))))))))) (b 925 (b 924 (l (C 111 (M 187 11 (V 20 (M 326 21 (M (-540) 34 (M (-187) 37 (M 348 38 (M 431 55 (M (-48) 60 (M0 270 61))))))))))) (l (V 5 (M0 (-2) 19)))) (b 926 (l (C (-134) (M (-226) 11 (M (-393) 21 (M 652 34 (M (-420) 38 (M (-520) 55 (M 58 60 (M0 (-326) 61))))))))) (l (C 25 (M 43 11 (M 75 21 (M (-124) 34 (M 80 38 (M 99 55 (M (-11) 60 (M0 62 61)))))))))))) (b 931 (b 929 (b 928 (l (V 7 (M0 (-2) 43))) (l (C 1 (N 7 (M0 2 43))))) (b 930 (l (N 5 (v 43))) (l (C 3 (N 20 (M0 4 70)))))) (b 933 (b 932 (l (M (-4) 70 (v 71))) (l (C 3 (V 17 (N 20 (M0 4 73)))))) (b 934 (l (N2 17 (V 71 (M0 (-4) 73)))) (b 935 (l (C 3 (V 17 (V 26 (N 55 (M0 4 74)))))) (l (N2 17 (V 71 (M0 (-4) 74)))))))))))) (b 1003 (b 969 (b 952 (b 944 (b 940 (b 938 (b 937 (l (C 3 (V 17 (V 26 (V 27 (M0 4 75)))))) (l (N2 17 (V 71 (M0 (-4) 75))))) (b 939 (l (N 17 (N 26 (V 55 (M0 (-2) 76))))) (l (V 17 (V 26 (N 55 (M0 2 76))))))) (b 942 (b 941 (l (T 1 (N 2 (V 3 (V 8 (N 14 (N 18 (V 45 (M0 5 71))))))))) (l (C (-1) (M (-12) 1 (T 2 (N2 3 (T 8 (N 12 (M 4 14 (M (-11) 18 (V 21 (M (-3) 26 (M (-6) 45 (N2 58 (M0 (-24) 71))))))))))))))) (b 943 (l (v 70)) (l (C (-1) (v 7)))))) (b 948 (b 946 (b 945 (l (C 2 (G 38))) (l (C (-1) (v 33)))) (b 947 (l (C (-3) (V 20 (M0 (-4) 70)))) (l (C (-1) (G 74))))) (b 950 (b 949 (l (G 76)) (l (v 23))) (b 951 (l (C (-3) (v 70))) (l (C 2 (N2 1 (V 2 (N 3 (N 8 (V 14 (V 18 (N 45 (M0 (-5) 71)))))))))))))) (b 960 (b 956 (b 954 (b 953 (l (C (-1) (G 28))) (l (C 1 (N 8 (N 14 (T 17 (V 18 (N2 26 (G 45))))))))) (b 955 (l (C (-2) (N2 4 (N 21 (T 34 (N 38 (N 58 (M0 (-12) 71)))))))) (l (C (-2) (N2 70 (v 76)))))) (b 958 (b 957 (l (N 11 (v 57))) (l (v 44))) (b 959 (l (C (-1) (v 44))) (l (C (-1) (M (-4) 1 (V 2 (N 3 (M (-3) 18 (T 27 (N2 34 (N2 44 (M0 (-3) 45))))))))))))) (b 964 (b 962 (b 961 (l (C (-1) (N 4 (v 27)))) (l (C (-1) (V 20 (v 21))))) (b 963 (l (V 21 (N 26 (M0 (-16) 65)))) (l (N 21 (V 26 (M0 16 65)))))) (b 966 (b 965 (l (V 20 (M0 (-2) 68))) (l (N 20 (M0 2 68)))) (b 967 (l (T 1 (N 2 (V 3 (N 14 (T 18 (T 45 (M0 3 71)))))))) (b 968 (l (C (-1) (M (-6) 1 (N2 12 (T 14 (T 21 (N2 58 (M0 (-3) 71)))))))) (l (C (-1) (v 52))))))))) (b 986 (b 977 (b 973 (b 971 (b 970 (l (C (-1) (V 0 (G 34)))) (l (C (-6) (v 38)))) (b 972 (l (G 70)) (l (C 1 (G 70))))) (b 975 (b 974 (l (C 1 (G 65))) (l (C (-21) (v 38)))) (b 976 (l (C (-2) (v 68))) (l (C (-9) (v 35)))))) (b 981 (b 979 (b 978 (l (v 64)) (l (C (-7) (v 35)))) (b 980 (l (C (-9) (v 38))) (l (G 68)))) (b 983 (b 982 (l (v 68)) (l (G 61))) (b 984 (l (C (-1) (v 73))) (b 985 (l (C (-11) (v 13))) (l (N 1 (v 3)))))))) (b 994 (b 990 (b 988 (b 987 (l (C (-16) (v 5))) (l (C (-1) (N 12 (G 58))))) (b 989 (l (C 30 (M 28 0 (M 29 1 (M (-37) 3 (M 6 5 (M (-167) 7 (M (-54) 8 (M 25 9 (M (-46) 11 (M (-14) 12 (M 10 13 (M 107 16 (M 4 18 (M 167 19 (M 107 20 (M (-30) 21 (M (-81) 24 (M 18 25 (M (-24) 26 (M 107 32 (M (-102) 34 (M 107 37 (M 107 38 (N 39 (M 24 40 (N2 41 (M (-67) 51 (M 64 52 (M 17 53 (V 64 (M0 107 68)))))))))))))))))))))))))))))))) (l (C (-1) (V 39 (G 64)))))) (b 992 (b 991 (l (C (-1) (M (-4) 1 (V 2 (N 3 (N 8 (N 12 (V 18 (T 27 (G 45)))))))))) (l (C (-1) (v 69)))) (b 993 (l (V 21 (N 26 (M0 (-16) 63)))) (l (N 17 (V 20 (M0 (-2) 65))))))) (b 998 (b 996 (b 995 (l (C 1 (V 17 (N 20 (M0 2 65))))) (l (N 17 (N2 65 (v 66))))) (b 997 (l (C 1 (N 20 (M0 2 67)))) (l (V 66 (M0 (-2) 67))))) (b 1000 (b 999 (l (N2 17 (N2 65 (v 66)))) (l (C 1 (V 17 (V 26 (N 55 (M0 2 68))))))) (b 1001 (l (N2 17 (V 66 (M0 (-2) 68)))) (b 1002 (l (C 1 (V 17 (V 26 (V 27 (M0 2 69)))))) (l (N2 17 (V 66 (M0 (-2) 69))))))))))) (b 1036 (b 1019 (b 1011 (b 1007 (b 1005 (b 1004 (l (V 1 (N 2 (V 3 (T 8 (N 18 (N 27 (V 34 (T 37 (V 59 (M0 3 66))))))))))) (l (C (-1) (M (-9) 1 (T 2 (N2 3 (V 14 (M (-6) 18 (V 21 (N 26 (M (-5) 37 (N 45 (N2 59 (M0 (-9) 66)))))))))))))) (b 1006 (l (C 4 (v 60))) (l (C 1 (N 11 (v 49)))))) (b 1009 (b 1008 (l (C (-3) (v 56))) (l (C (-5) (v 56)))) (b 1010 (l (C 3 (v 60))) (l (C (-1) (v 46)))))) (b 1015 (b 1013 (b 1012 (l (C (-1) (V 5 (v 26)))) (l (C (-1) (V 6 (v 22))))) (b 1014 (l (C (-3) (v 59))) (l (C (-1) (V 11 (V 18 (T 20 (N 60 (M0 (-8) 62))))))))) (b 1017 (b 1016 (l (V 6 (T 21 (M0 2 60)))) (l (C (-1) (V 6 (T 21 (v 39)))))) (b 1018 (l (N 11 (N 18 (M 3 21 (M0 3 60))))) (l (C (-2) (V 13 (M0 (-2) 18)))))))) (b 1027 (b 1023 (b 1021 (b 1020 (l (C (-2) (V 11 (N 18 (N 21 (G 60)))))) (l (C (-1) (v 50)))) (b 1022 (l (C (-1) (V 5 (N 20 (v 55))))) (l (v 66)))) (b 1025 (b 1024 (l (C (-1) (N 6 (N 26 (N 33 (N 60 (M0 (-8) 62))))))) (l (V 5 (V 26 (v 33))))) (b 1026 (l (M 4 1 (T 8 (V 12 (N2 26 (M0 2 51)))))) (l (M 4 1 (V 2 (T 8 (V 12 (N 18 (N2 26 (N 30 (V 37 (M0 2 51))))))))))))) (b 1031 (b 1029 (b 1028 (l (M 142 1 (M (-42) 2 (M 14 3 (M 56 8 (M 28 12 (M (-70) 18 (M (-56) 26 (N2 30 (M 35 34 (M 14 37 (M0 56 51)))))))))))) (l (C (-1) (M (-4) 1 (N2 8 (N 12 (V 18 (T 26 (N 37 (M0 (-2) 51)))))))))) (b 1030 (l (C (-1) (M (-52) 1 (M 4 2 (M (-4) 3 (M (-12) 12 (M (-12) 18 (N2 26 (M 18 27 (M 12 30 (M (-8) 37 (M (-4) 45 (M (-4) 59 (G 64)))))))))))))) (l (V 35 (M0 (-2) 36))))) (b 1033 (b 1032 (l (C (-1) (G 49))) (l (C 30 (N 21 (V 26 (M0 32 63)))))) (b 1034 (l (C (-4) (v 11))) (b 1035 (l (C 18 (N 21 (V 26 (M0 32 63))))) (l (C (-3) (v 58))))))))) (b 1053 (b 1044 (b 1040 (b 1038 (b 1037 (l (C 16 (V 0 (M (-4) 11 (M0 4 37))))) (l (C 4 (G 49)))) (b 1039 (l (C (-10) (v 58))) (l (C (-11) (v 65))))) (b 1042 (b 1041 (l (C (-9) (v 58))) (l (N 0 (V 1 (N 3 (V 5 (N2 18 (M (-4) 20 (N2 37 (v 54)))))))))) (b 1043 (l (C (-4) (v 20))) (l (C (-11) (T 0 (N 1 (V 13 (G 52))))))))) (b 1048 (b 1046 (b 1045 (l (C 14 (G 56))) (l (C (-26) (M 28 1 (N 2 (V 3 (M (-4) 8 (M 6 12 (M (-4) 14 (M 11 18 (N2 27 (M (-6) 30 (M0 3 45))))))))))))) (b 1047 (l (C 7 (G 58))) (l (C 3 (G 58))))) (b 1050 (b 1049 (l (C (-14) (V 21 (N 26 (M0 (-32) 63))))) (l (C (-2) (V 11 (G 49))))) (b 1051 (l (C 93 (G 27))) (b 1052 (l (C 2 (G 62))) (l (C 24 (N 21 (V 26 (M0 32 63)))))))))) (b 1061 (b 1057 (b 1055 (b 1054 (l (V 11 (N 37 (N 38 (N 41 (N 59 (M0 2 61))))))) (l (v 57))) (b 1056 (l (C (-2) (V 62 (M0 (-2) 63)))) (l (C (-45) (M 3 1 (M 13 3 (M 17 5 (M (-13) 7 (M (-9) 8 (M 17 9 (M (-10) 10 (M 17 11 (M 19 16 (M 17 17 (M (-7) 18 (M 3 21 (M 17 24 (M (-18) 25 (M 22 26 (M 17 31 (M 22 32 (M (-11) 40 (M0 (-11) 41))))))))))))))))))))))) (b 1059 (b 1058 (l (C (-1) (N 18 (v 50)))) (l (C (-1) (N 18 (v 57))))) (b 1060 (l (C 1 (N 12 (M 3 14 (V 40 (G 59)))))) (l (V 8 (M0 (-2) 42)))))) (b 1065 (b 1063 (b 1062 (l (C 17 (v 21))) (l (C (-39) (v 19)))) (b 1064 (l (C (-39) (v 13))) (l (C (-31) (v 49))))) (b 1067 (b 1066 (l (C (-2) (v 8))) (l (C (-6) (v 62)))) (b 1068 (l (C (-1) (N 4 (V 8 (M0 2 37))))) (b 1069 (l (C (-17) (v 33))) (l (C (-1) (G 59))))))))))))))
private def p77GPA:RArray P77PA:=p77MapAt p77GAt
private theorem row0 {za ze zi zm:ℤ} (given:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0))):0<=(-1)*zm\/0<=ze+((-1)*zi+(za+((-1)*zm)))\/0<=(-1)*ze+(zi+((-1)*za+(zm+(2*(((((za+ze)-zi)-zm)/2))))))\/False:=by omega
private theorem row1 (zT zf zpi zzd:ℤ):0<=(-4)*zzd+(zpi+((-1)*((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/0<=(-1)*zf+((-4)*zT+((-1)*((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/False:=by omega
private theorem row2 {zl zo zs:ℤ} (given:((zs>0)->(zl=((2*zs)-zo)))):0<=(-1)*zs\/0<=zo+(zl+((-2)*zs))\/False:=by omega
private theorem row3 {ze zf zg1 zzd:ℤ} (given:(((4*(zg1-zzd))>=ze)\/((4*(zg1-zzd))>=(zf-(4*zzd))))):0<=(-1)*ze+((-4)*zzd+(4*zg1))\/0<=(-1)*zf+(4*zg1)\/False:=by omega
private theorem row4 {zg1 zzd:ℤ} (given:((zg1=0)\/(zzd=0))):0<=(-1)*zg1\/0<=(-1)*zzd\/False:=by omega
private theorem row5 (zm ztheta:ℤ):0<=(-1)*((max 0 ((2*zm)-ztheta)))\/0<=2*zm+((-1)*ztheta+((-1)*((max 0 ((2*zm)-ztheta)))))\/False:=by omega
private theorem row6 (za ze zh zi zm:ℤ):0<=(-1)*ze+(4*zi+(4*zm+((-1)*((max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))))\/0<=2*zi+(za+(2*zm+((-1)*zh+((-1)*((max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))))))\/False:=by omega
private theorem row7 (za ze zh zi zm:ℤ):0<=3*zi+(za+((-1)*((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))))\/0<=((max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))+((-1)*((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))))\/False:=by omega
private theorem row8 (za ze zi zm ztheta:ℤ):0<=(-1)*((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi)))\/0<=(-1)*ze+(zi+((-1)*za+(ztheta+((-1)*(((zm+1)/2))+((-1)*((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))))))))\/False:=by omega
private theorem row9 {zR za zi zm ztheta:ℤ} (given:(((ztheta-zm)<((zm+1)/2))->((((ztheta-zm)-zi)-za)=(2*zR)))):0<=(-1)*zm+(ztheta+((-1)*(((zm+1)/2))))\/0<=(-1)*zi+((-1)*za+((-1)*zm+(ztheta+((-2)*zR))))\/False:=by omega
private theorem row10 (zm ztheta:ℤ):0<=(-1)*(((zm+1)/2))+(((min ((zm+1)/2) (ztheta-zm))))\/0<=zm+((-1)*ztheta+(((min ((zm+1)/2) (ztheta-zm)))))\/False:=by omega
private theorem row11 {zU zY zZ:ℤ} (given:((zZ>=zU)\/(zZ>=zY))):0<=(-1)*zU+(zZ)\/0<=(-1)*zY+(zZ)\/False:=by omega
private theorem row12 {ze zg zy zyy:ℤ} (given:(((zy-(4*zyy))>=ze)\/((zy-(4*zyy))>=(4*(zg-zyy))))):0<=(-1)*ze+(zy+((-4)*zyy))\/0<=zy+((-4)*zg)\/False:=by omega
private theorem row13 {zU zY zZ:ℤ} (given:((zY>=zU)\/(zY>=zZ))):0<=zY+((-1)*zU)\/0<=zY+((-1)*zZ)\/False:=by omega
private theorem row14 {ze zg zy zyy:ℤ} (given:((ze>=(zy-(4*zyy)))\/(ze>=(4*(zg-zyy))))):0<=ze+((-1)*zy+(4*zyy))\/0<=ze+((-4)*zg+(4*zyy))\/False:=by omega
private theorem row15 {zY zx:ℤ} (given:((zY>=zx)\/(zY>=0))):0<=(-1)*zx+(zY)\/0<=zY\/False:=by omega
private theorem row16 (za ze zi zm zo zyy:ℤ):0<=(-1)*((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))+(((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))))\/0<=(-1)*ze+((-1)*zo+((-2)*zyy+(((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))))))\/False:=by omega
private theorem row17 (za ze zi zm:ℤ):0<=(-1)*((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))\/0<=(-1)+(za+(((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))+((-1)*((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))))))\/False:=by omega
private theorem row18 (za ze zi zm:ℤ):0<=(-1)*((((za+(3*(ze-zi)))+1)/2))+(((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))\/0<=(-2)*ze+(zi+((-1)*(((zm+1)/2))+(((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))))\/False:=by omega
private theorem row19 {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)*zy+(((if (zg>0) then 1 else 0)))\/False:=by omega
private theorem row20 {zR zT zf zg1 zpi zs zzd:ℤ} (given:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zf)-(4*zT))))))):0<=(-1)*zs\/0<=(-1)*zs+(((max ((-zzd)-zR) ((-zg1)-zT))))\/False:=by omega
private theorem row21 {zU zY zZ:ℤ} (given:((zU>=zZ)\/(zU>=zY))):0<=zU+((-1)*zZ)\/0<=(-1)*zY+(zU)\/False:=by omega
private theorem row22 (zR zT zg1 zzd:ℤ):0<=(-1)*zzd+((-1)*zR+((-1)*((max ((-zzd)-zR) ((-zg1)-zT)))))\/0<=(-1)*zg1+((-1)*zT+((-1)*((max ((-zzd)-zR) ((-zg1)-zT)))))\/False:=by omega
private theorem row23 {zY zx:ℤ} (given:((zx<=0)\/(zY<=0))):0<=(-1)*zx\/0<=(-1)*zY\/False:=by omega
private theorem row24 {zY zx:ℤ} (given:((zx>=zY)\/(zx>=0))):0<=zx+((-1)*zY)\/0<=zx\/False:=by omega
private theorem row25 (za ze zi zm:ℤ):0<=ze+((-1)*zi+(za+((-1)*zm+((-2)*(((((za+ze)-zi)-zm)/2))))))\/False:=by omega
private theorem row26 (za ze zi zm zo zyy:ℤ):0<=ze+(zo+(2*zyy+((-1)*((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))))))\/False:=by omega
private theorem row27 (za ze zi zm:ℤ):0<=2*ze+((-1)*zi+((((zm+1)/2))+((-1)*((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))))\/False:=by omega
private theorem row28 (zT zf zpi zzd:ℤ):0<=4*zzd+((-1)*zpi+(((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/False:=by omega
private theorem row29 (zT zf zpi zzd:ℤ):0<=zf+(4*zT+(((max (zpi-(4*zzd)) ((-zf)-(4*zT))))))\/False:=by omega
private theorem row30 {za ze zh zi zm zpi:ℤ} (given:(zpi=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))):0<=zpi+((-1)*((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))))\/False:=by omega
private theorem row31 (za ze zi zm ztheta:ℤ):0<=((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi)))\/False:=by omega
private theorem row32 (za ze zi zm ztheta:ℤ):0<=ze+((-1)*zi+(za+((-1)*ztheta+((((zm+1)/2))+(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))))))))\/False:=by omega
private theorem row33 {zi zl zm ztheta:ℤ} (given:(zl<=((max 0 ((2*zm)-ztheta))+(2*zi)))):0<=2*zi+((-1)*zl+(((max 0 ((2*zm)-ztheta)))))\/False:=by omega
private theorem row34 {zf zl:ℤ} (given:((zl%2)=zf)):0<=zl+((-1)*zf+((-2)*((zl/2))))\/False:=by omega
private theorem row35 {zf zl:ℤ} (given:((zl%2)=zf)):0<=(-1)*zl+(zf+(2*((zl/2))))\/False:=by omega
private theorem row36 (zm ztheta:ℤ):0<=(-2)*zm+(ztheta+(((max 0 ((2*zm)-ztheta)))))\/False:=by omega
private theorem row37 {za zz:ℤ} (given:(zz=(za%2))):0<=zz+((-1)*za+(2*((za/2))))\/False:=by omega
private theorem row38 (zm:ℤ):0<=1+(zm+((-2)*(((zm+1)/2))))\/False:=by omega
private theorem row39 (zm ztheta:ℤ):0<=(((zm+1)/2))+((-1)*((min ((zm+1)/2) (ztheta-zm))))\/False:=by omega
private theorem row40 {zm ztheta:ℤ} (given:(zm<=(2*ztheta))):0<=(-1)*zm+(2*ztheta)\/False:=by omega
private theorem row41 (za ze zh zi zm:ℤ):0<=ze+((-4)*zi+((-4)*zm+(((max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))))\/False:=by omega
private theorem row42 (za ze zh zi zm:ℤ):0<=(-3)*zi+((-1)*za+(((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))))\/False:=by omega
private theorem row43 (za ze zh zi zm:ℤ):0<=(-1)*((max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))+(((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))))\/False:=by omega
private theorem row44 (za ze zh zi zm:ℤ):0<=(-2)*zi+((-1)*za+((-2)*zm+(zh+(((max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))))))\/False:=by omega
private theorem row45 {zg zo ztheta:ℤ} (given:(ztheta=(zo+(2*zg)))):0<=(-1)*zo+(ztheta+((-2)*zg))\/False:=by omega
private theorem row46 (zm ztheta:ℤ):0<=((max 0 ((2*zm)-ztheta)))\/False:=by omega
private theorem row47 {za zh zo zy:ℤ} (given:((za+zh)=((2*zo)+zy))):0<=za+(zh+((-2)*zo+((-1)*zy)))\/False:=by omega
private theorem row48 {zT zpi:ℤ} (given:((4*zT)>=((-zpi)-1))):0<=1+(zpi+(4*zT))\/False:=by omega
private theorem row49 {za ze zh zi zm zpi:ℤ} (given:(zpi=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))):0<=(-1)*zpi+(((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))))\/False:=by omega
private theorem row50 {zR ze zpi:ℤ} (given:((4*zR)>=(((-zpi)-1)+ze))):0<=1+((-1)*ze+(4*zR+(zpi)))\/False:=by omega
private theorem row51 {ze zi:ℤ} (given:(zi<=ze)):0<=ze+((-1)*zi)\/False:=by omega
private theorem row52 {zQ zd zg1:ℤ} (given:(zQ=(zd+(2*zg1)))):0<=(-1)*zd+(zQ+((-2)*zg1))\/False:=by omega
private theorem row53 (zm ztheta:ℤ):0<=(-1)*zm+(ztheta+((-1)*((min ((zm+1)/2) (ztheta-zm)))))\/False:=by omega
private theorem row54 {zg zo ztheta:ℤ} (given:(ztheta=(zo+(2*zg)))):0<=zo+((-1)*ztheta+(2*zg))\/False:=by omega
private theorem row55 {zR za zi zm ztheta:ℤ} (given:(((min ((zm+1)/2) (ztheta-zm))-zi)<=(za+(2*zR)))):0<=zi+(za+(2*zR+((-1)*((min ((zm+1)/2) (ztheta-zm))))))\/False:=by omega
private theorem row56 {zQ zd zg1:ℤ} (given:(zQ=(zd+(2*zg1)))):0<=zd+((-1)*zQ+(2*zg1))\/False:=by omega
private theorem row57 {zQ zR za ze zg zi zm zo ztheta:ℤ} (given:(((((zo+zg)-za)-zR)-(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)):0<=za+((-1)*zo+((-1)*zg+(zQ+(zR+(((((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)))))))\/False:=by omega
private theorem row58 (za ze zi zm ztheta:ℤ):0<=1+(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi)))+((-2)*((((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2))))\/False:=by omega
private theorem row59 {zR zT zU za zg zo:ℤ} (given:(zU=((((zo+(2*zg))+zT)-za)-(2*zR)))):0<=za+((-1)*zo+((-2)*zg+(2*zR+((-1)*zT+(zU)))))\/False:=by omega
private theorem row60 (zR zT zg1 zzd:ℤ):0<=zzd+(zR+(((max ((-zzd)-zR) ((-zg1)-zT)))))\/False:=by omega
private theorem row61 {zd zf zo:ℤ} (given:(zo=((2*zd)+zf))):0<=(-1)*zo+(zf+(2*zd))\/False:=by omega
private theorem row62 {zf zy:ℤ} (given:(zy=zf)):0<=zy+((-1)*zf)\/False:=by omega
private theorem row63 (za ze zi zm:ℤ):0<=((((za+(3*(ze-zi)))+1)/2))+((-1)*((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))))\/False:=by omega
private theorem row64 (za ze zi:ℤ):0<=(-3)*ze+(3*zi+((-1)*za+(2*((((za+(3*(ze-zi)))+1)/2)))))\/False:=by omega
private theorem row65 (za ze zi zm:ℤ):0<=1+((-1)*za+((-1)*((min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))+(((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))))))\/False:=by omega
private theorem row66 (za ze zi zm zo zyy:ℤ):0<=((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))+((-1)*((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))))\/False:=by omega
private theorem row67 (za ze zi:ℤ):0<=1+(3*ze+((-3)*zi+(za+((-2)*((((za+(3*(ze-zi)))+1)/2))))))\/False:=by omega
private theorem row68 {ze:ℤ} (given:(ze<=1)):0<=1+((-1)*ze)\/False:=by omega
private theorem row69 {zT zi zk:ℤ} (given:(((zT+zk)+(3*zi))>=0)):0<=3*zi+(zk+(zT))\/False:=by omega
private theorem row70 {ze:ℤ} (given:(ze>=0)):0<=ze\/False:=by omega
private theorem row71 {zR zY za zg zl zo:ℤ} (given:((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))):0<=2*za+((-1)*zo+((-2)*zg+(zl+(4*zR+(2*zY)))))\/False:=by omega
private theorem row72 {zR zZ za zg zo zyy:ℤ} (given:(zZ=((((zo+zg)+zyy)-za)-zR))):0<=(-1)*za+(zo+(zg+((-1)*zR+(zyy+((-1)*zZ)))))\/False:=by omega
private theorem row73 {zyy zzd:ℤ} (given:(zyy=zzd)):0<=zzd+((-1)*zyy)\/False:=by omega
private theorem row74 {zg1:ℤ} (given:(zg1>=0)):0<=zg1\/False:=by omega
private theorem row75 {zR zT zU za zg zo:ℤ} (given:(zU=((((zo+(2*zg))+zT)-za)-(2*zR)))):0<=(-1)*za+(zo+(2*zg+((-2)*zR+(zT+((-1)*zU)))))\/False:=by omega
private theorem row76 {zg zg1:ℤ} (given:(zg=zg1)):0<=(-1)*zg+(zg1)\/False:=by omega
private theorem row77 {zh zi:ℤ} (given:(zh>=(-zi))):0<=zi+(zh)\/False:=by omega
private theorem row78 {za zh zo zy:ℤ} (given:((za+zh)=((2*zo)+zy))):0<=(-1)*za+((-1)*zh+(2*zo+(zy)))\/False:=by omega
private theorem row79 {zy:ℤ} (given:(zy<=1)):0<=1+((-1)*zy)\/False:=by omega
private theorem row80 {zzd:ℤ} (given:(zzd>=0)):0<=zzd\/False:=by omega
private theorem row81 {zd zf zo:ℤ} (given:(zo=((2*zd)+zf))):0<=zo+((-1)*zf+((-2)*zd))\/False:=by omega
private theorem row82 (zR zT zg1 zzd:ℤ):0<=zg1+(zT+(((max ((-zzd)-zR) ((-zg1)-zT)))))\/False:=by omega
private theorem row83 {zb:ℤ} (given:(zb>=0)):0<=zb\/False:=by omega
private theorem row84 {zg:ℤ} (given:(zg>=0)):0<=zg\/False:=by omega
private theorem row85 {zs:ℤ} (given:(zs>=0)):0<=zs\/False:=by omega
private theorem row86 {zR zY za zg zl zo:ℤ} (given:((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))):0<=(-2)*za+(zo+(2*zg+((-1)*zl+((-4)*zR+((-2)*zY)))))\/False:=by omega
private theorem row87 {zR zZ za zg zo zyy:ℤ} (given:(zZ=((((zo+zg)+zyy)-za)-zR))):0<=za+((-1)*zo+((-1)*zg+(zR+((-1)*zyy+(zZ)))))\/False:=by omega
private theorem row88 {zy:ℤ} (given:(zy>=0)):0<=zy\/False:=by omega
private theorem row89 {zg zg1:ℤ} (given:(zg=zg1)):0<=zg+((-1)*zg1)\/False:=by omega
private theorem row90 (za:ℤ):0<=1+((-1)*za+(2*((za/2))))\/False:=by omega
private theorem row91 {zi:ℤ} (given:(zi>=0)):0<=zi\/False:=by omega
private theorem row92 {za zz:ℤ} (given:(zz=(za%2))):0<=(-1)*zz+(za+((-2)*((za/2))))\/False:=by omega
private theorem row93 {za:ℤ} (given:(za>=0)):0<=za\/False:=by omega
private theorem row94 {zH:ℤ} (given:(zH>=0)):0<=zH\/False:=by omega
private theorem row95 {zm:ℤ} (given:(zm>=0)):0<=zm\/False:=by omega
private theorem row96 (zm:ℤ):0<=(-1)*zm+(2*(((zm+1)/2)))\/False:=by omega
private theorem row97 {zi zk zm:ℤ} (given:(zk>=((2*((zm+1)/2))-(2*zi)))):0<=2*zi+(zk+((-2)*(((zm+1)/2))))\/False:=by omega
private theorem row98 {zH zR za zk zx:ℤ} (given:((2*zx)=(((zk+(4*zH))-(2*za))-(4*zR)))):0<=2*za+((-1)*zk+(4*zR+((-4)*zH+(2*zx))))\/False:=by omega
private theorem row99 {zH zR za zk zx:ℤ} (given:((2*zx)=(((zk+(4*zH))-(2*za))-(4*zR)))):0<=(-2)*za+(zk+((-4)*zR+(4*zH+((-2)*zx))))\/False:=by omega
private theorem row100 {zyy zzd:ℤ} (given:(zyy=zzd)):0<=(-1)*zzd+(zyy)\/False:=by omega
private theorem row101 {zf zy:ℤ} (given:(zy=zf)):0<=(-1)*zy+(zf)\/False:=by omega
private theorem row102 {zl zo zs:ℤ} (given:(zl<=((2*zs)-zo))):0<=(-1)*zo+((-1)*zl+(2*zs))\/False:=by omega
private theorem row103 {zd zi zzd:ℤ} (given:((-zi)<=(zd+(2*zzd)))):0<=zi+(2*zzd+(zd))\/False:=by omega
private theorem row104 (zR zT:ℤ):0<=zR+((-1)*zT+((-8)*(((zR-zT)/8))))\/False:=by omega
private theorem row105 {za ze zh zi zm zo:ℤ} (given:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/((2*zm)<=zh)))):zo+((-2)*((zo/2)))<0\/zi<0\/1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)+(zi)\/0<=(-1)+(zo+((-2)*((zo/2))))\/0<=za+((-1)*zm)\/0<=(-2)*zm+(zh)\/False:=by omega
private theorem row106 {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=zy+((-1)*((if (zg>0) then 1 else 0)))\/False:=by omega
private theorem row107 {zP zd zg zg1 zyy zzd:ℤ} (given:(((2*(zg1+zyy))>=(zP-zd))\/((2*(zg1+zyy))>=(2*(zg+zzd))))):0<=zd+(2*zg1+(2*zyy+((-1)*zP)))\/0<=(-1)*zg+((-1)*zzd+(zg1+(zyy)))\/False:=by omega
private theorem row108 {ze zf zg1 zzd:ℤ} (given:((ze>=(zf-(4*zzd)))\/(ze>=(4*(zg1-zzd))))):0<=ze+((-1)*zf+(4*zzd))\/0<=ze+(4*zzd+((-4)*zg1))\/False:=by omega
private theorem row109 {ze zf zg1 zzd:ℤ} (given:(((zf-(4*zzd))>=ze)\/((zf-(4*zzd))>=(4*(zg1-zzd))))):0<=(-1)*ze+(zf+((-4)*zzd))\/0<=zf+((-4)*zg1)\/False:=by omega
private theorem row110 {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)*zf+(((if (zg1>0) then 1 else 0)))\/False:=by omega
private theorem row111 {zP zd zf zy zyy zzd:ℤ} (given:(((zy-(4*zyy))>=(zf-(4*zzd)))\/((zy-(4*zyy))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))):0<=zy+((-1)*zf+(4*zzd+((-4)*zyy)))\/0<=zy+(4*zzd+(2*zd+((-2)*zP)))\/False:=by omega
private theorem row112 {ze zg zy zyy:ℤ} (given:(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(zy-(4*zyy))))):0<=(-1)*ze+(4*zg+((-4)*zyy))\/0<=(-1)*zy+(4*zg)\/False:=by omega
private theorem row113 {ze zf zg zg1 zy:ℤ} (given:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))):1+((-1)*ze)<0\/0<=(-1)*ze\/0<=zf+((-1)*((if (zg1>0) then 1 else 0)))\/False:=by omega
private theorem row114 {zR zT zf zg1 zpi zs zzd:ℤ} (given:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zf)-(4*zT))))))):0<=(-1)*zs\/0<=(-4)*zs+(((max (zpi-(4*zzd)) ((-zf)-(4*zT)))))\/False:=by omega
private theorem row115 {zP zR zd zg zg1 zl zo zphi:ℤ} (given:((((((-zl)-zo)+(2*zg1))-(2*zg))>=((((2*zR)+zP)-zd)-(2*zg)))\/(((((-zl)-zo)+(2*zg1))-(2*zg))>=(2*zphi)))):0<=(-1)*zo+((-1)*zl+(zd+(2*zg1+((-2)*zR+((-1)*zP)))))\/0<=(-1)*zo+((-2)*zg+((-1)*zl+(2*zg1+((-2)*zphi))))\/False:=by omega
private theorem row116 {zR zT zg1 zphi zzd:ℤ} (given:(((zg1+zT)>=(zzd+zR))\/((zg1+zT)>=zphi))):0<=(-1)*zzd+(zg1+((-1)*zR+(zT)))\/0<=zg1+(zT+((-1)*zphi))\/False:=by omega
private theorem row117 {za zd ze zg1 zi zm zo zyy:ℤ} (given:((zm>0)->((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))<=((((((2*(zd+(2*zg1)))+(2*zyy))+za)+ze)-zi)-zm)))):0<=(-1)*zm\/0<=ze+((-1)*zi+(za+((-1)*zm+(2*zd+(4*zg1+(2*zyy+((-1)*((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))))))))))\/False:=by omega
private theorem row118 {zQ za ze zg zi zm:ℤ} (given:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ))))):0<=(-1)*zg\/0<=ze+((-1)*zi+(za+((-1)*zm+(2*zQ))))\/False:=by omega
private theorem row119 (zh zi zm ztheta:ℤ):0<=(-1)*((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))\/0<=(-1)*zi+((-1)*zh+(ztheta+((-1)*(((zm+1)/2))+((-1)*((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))))))\/False:=by omega
private theorem row120 {zR za zi zm ztheta:ℤ} (given:(((ztheta-zm)<((zm+1)/2))->((((ztheta-zm)-zi)-za)=(2*zR)))):0<=(-1)*zm+(ztheta+((-1)*(((zm+1)/2))))\/0<=zi+(za+(zm+((-1)*ztheta+(2*zR))))\/False:=by omega
private theorem row121 {zP zd zf zy zyy zzd:ℤ} (given:(((zf-(4*zzd))>=(zy-(4*zyy)))\/((zf-(4*zzd))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))):0<=(-1)*zy+(zf+((-4)*zzd+(4*zyy)))\/0<=zf+(2*zd+(4*zyy+((-2)*zP)))\/False:=by omega
private theorem row122 {zP zT zd zl zo zphi zyy zzd:ℤ} (given:((((((2*zT)+zP)-zd)-(2*zyy))>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/(((((2*zT)+zP)-zd)-(2*zyy))>=(2*zphi)))):0<=zo+(zl+((-2)*zzd+((-1)*zd+(2*zT+(zP)))))\/0<=(-1)*zd+(2*zT+((-2)*zyy+(zP+((-2)*zphi))))\/False:=by omega
private theorem row123 {zP zT zd zl zo zphi zyy zzd:ℤ} (given:((((((-zl)-zo)+(2*zzd))-(2*zyy))>=((((2*zT)+zP)-zd)-(2*zyy)))\/(((((-zl)-zo)+(2*zzd))-(2*zyy))>=(2*zphi)))):0<=(-1)*zo+((-1)*zl+(2*zzd+(zd+((-2)*zT+((-1)*zP)))))\/0<=(-1)*zo+((-1)*zl+(2*zzd+((-2)*zyy+((-2)*zphi))))\/False:=by omega
private theorem row124 (zg zg1:ℤ):0<=(-1)*zg+(((min zg zg1)))\/0<=(-1)*zg1+(((min zg zg1)))\/False:=by omega
private theorem row125 {zg zyy:ℤ} (given:((zg=0)\/(zyy=0))):0<=(-1)*zg\/0<=(-1)*zyy\/False:=by omega
private theorem row126 {zP zT zd zl zo zphi zyy zzd:ℤ} (given:(((2*zphi)>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/((2*zphi)>=((((2*zT)+zP)-zd)-(2*zyy))))):0<=zo+(zl+((-2)*zzd+(2*zyy+(2*zphi))))\/0<=zd+((-2)*zT+(2*zyy+((-1)*zP+(2*zphi))))\/False:=by omega
private theorem row127 {zP zd zf zy zyy zzd:ℤ} (given:(((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zy-(4*zyy)))\/((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zf-(4*zzd))))):0<=(-1)*zy+((-4)*zzd+((-2)*zd+(2*zP)))\/0<=(-1)*zf+((-2)*zd+((-4)*zyy+(2*zP)))\/False:=by omega
private theorem row128 {zP zd zg zg1 zyy zzd:ℤ} (given:(((2*(zg+zzd))>=(zP-zd))\/((2*(zg+zzd))>=(2*(zg1+zyy))))):0<=2*zg+(2*zzd+(zd+((-1)*zP)))\/0<=zg+(zzd+((-1)*zg1+((-1)*zyy)))\/False:=by omega
private theorem row129 {zR zT zg1 zphi zzd:ℤ} (given:(((zzd+zR)>=(zg1+zT))\/((zzd+zR)>=zphi))):0<=zzd+((-1)*zg1+(zR+((-1)*zT)))\/0<=zzd+(zR+((-1)*zphi))\/False:=by omega
private theorem row130 {zR zT zg1 zphi zzd:ℤ} (given:((zphi>=(zzd+zR))\/(zphi>=(zg1+zT)))):0<=(-1)*zzd+((-1)*zR+(zphi))\/0<=(-1)*zg1+((-1)*zT+(zphi))\/False:=by omega
private theorem row131 {zP zd zg zg1 zyy zzd:ℤ} (given:(((zP-zd)>=(2*(zg+zzd)))\/((zP-zd)>=(2*(zg1+zyy))))):0<=(-2)*zg+((-2)*zzd+((-1)*zd+(zP)))\/0<=(-1)*zd+((-2)*zg1+((-2)*zyy+(zP)))\/False:=by omega
private theorem row132 (zphi:ℤ):0<=(-1)*((max 0 (-zphi)))\/0<=(-1)*zphi+((-1)*((max 0 (-zphi))))\/False:=by omega
private theorem row133 (zg zg1:ℤ):0<=zg1+((-1)*((min zg zg1)))\/False:=by omega
private theorem row134 {zH ze:ℤ} (given:(zH<=ze)):0<=ze+((-1)*zH)\/False:=by omega
private theorem row135 (zh zi zm ztheta:ℤ):0<=zi+(zh+((-1)*ztheta+((((zm+1)/2))+(((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))))))\/False:=by omega
private theorem row136 {zf:ℤ} (given:(zf>=0)):0<=zf\/False:=by omega
private theorem row137 (zphi:ℤ):0<=zphi+(((max 0 (-zphi))))\/False:=by omega
private theorem row138 {zP zd:ℤ} (given:(zP>=zd)):0<=(-1)*zd+(zP)\/False:=by omega
private theorem row139 {zphi zs:ℤ} (given:(zs=(max 0 (-zphi)))):0<=zs+((-1)*((max 0 (-zphi))))\/False:=by omega
private theorem row140 (za:ℤ):0<=za+((-2)*((za/2)))\/False:=by omega
private theorem row141 (za ze zi zm:ℤ):0<=((max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)))\/False:=by omega
private theorem row142 (zo:ℤ):0<=zo+((-2)*((zo/2)))\/False:=by omega
private theorem row143 (zo:ℤ):0<=1+((-1)*zo+(2*((zo/2))))\/False:=by omega
private theorem row144 (zh zi zm ztheta:ℤ):0<=1+(((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))+((-2)*((((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))))\/False:=by omega
private theorem row145 {zP zR zg zh zi zm ztheta:ℤ} (given:((((zg-zi)-zR)-(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))<=zP)):0<=zi+((-1)*zg+(zR+(zP+(((((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))))))\/False:=by omega
private theorem row146 {zH zi:ℤ} (given:((zH+zi)<=1)):0<=1+((-1)*zi+((-1)*zH))\/False:=by omega
private theorem row147 {zyy:ℤ} (given:(zyy>=0)):0<=zyy\/False:=by omega
private theorem row148 {zf:ℤ} (given:(zf<=1)):0<=1+((-1)*zf)\/False:=by omega
private theorem row149 {zP zd:ℤ} (given:((zP+zd)>=0)):0<=zd+(zP)\/False:=by omega
private theorem row150 {zP za zb zd zi zk zl zo zs zz:ℤ} (given:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-zz)+(28*zi))-(6*zb))+(3*zP))>=0)):0<=28*zi+((-1)*zz+(za+((-4)*zo+(6*zk+((-4)*zl+(11*zd+((-2)*zs+((-6)*zb+(3*zP)))))))))\/False:=by omega
private theorem row151 {zphi zs:ℤ} (given:(zs=(max 0 (-zphi)))):0<=(-1)*zs+(((max 0 (-zphi))))\/False:=by omega
private theorem row152 {zR za zb zk:ℤ} (given:(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0))):(-1)+(za)<0\/0<=(-2)+(zb)\/0<=(-1)*zb\/0<=(-2)+(za)\/0<=1+(zk)\/0<=(-3)+((-1)*zk)\/0<=zR\/False:=by omega
private theorem row153 {za zb zi zk zm:ℤ} (given:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi))))):0<=(-1)*zm\/0<=(-2)+(zb)\/0<=(-1)*zb\/0<=(-1)+(2*zi+((-1)*zm+(zk)))\/False:=by omega
private theorem row154 {za zb zi zk zm:ℤ} (given:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi))))):za<0\/0<=(-2)+(zb)\/0<=(-1)*zb\/0<=(-1)+(za)\/0<=(-1)+(2*zi+((-1)*zm+(zk)))\/False:=by omega
private theorem row155 {zR zT:ℤ} (given:(((zR-zT)%64)=0)):0<=(-1)*zR+(zT+(64*(((zR-zT)/64))))\/False:=by omega
private theorem row156 (zR zT:ℤ):0<=zR+((-1)*zT+((-64)*(((zR-zT)/64))))\/False:=by omega
private theorem row157 (zl:ℤ):0<=zl+((-2)*((zl/2)))\/False:=by omega
private theorem row158 {zb zi:ℤ} (given:(zb<=zi)):0<=zi+((-1)*zb)\/False:=by omega
private theorem row159 {zP zR zd zg zg1 zl zo zphi:ℤ} (given:(((2*zphi)>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/((2*zphi)>=((((2*zR)+zP)-zd)-(2*zg))))):0<=zo+(2*zg+(zl+((-2)*zg1+(2*zphi))))\/0<=2*zg+(zd+((-2)*zR+((-1)*zP+(2*zphi))))\/False:=by omega
private theorem row160 (zT zphi zzd:ℤ):0<=3+(zzd+(zT+((-1)*zphi+(4*((((zphi-zT)-zzd)/4))))))\/False:=by omega
private theorem row161 {zg1 zsec zzd:ℤ} (given:((((zg1-zzd)-((zg1-zzd)%4))+(2*zzd))<=zsec)):0<=(-2)*zzd+(zsec+((-4)*(((zg1-zzd)/4))))\/False:=by omega
private theorem row162 (zg1 zzd:ℤ):0<=3+(zzd+((-1)*zg1+(4*(((zg1-zzd)/4)))))\/False:=by omega
private theorem row163 (zg1 zzd:ℤ):0<=(-1)*zzd+(zg1+((-2)*(((zg1-zzd)/2))))\/False:=by omega
private theorem row164 {zg1 zsec:ℤ} (given:((zg1-(zg1%4))<=zsec)):0<=(-4)*((zg1/4))+(zsec)\/False:=by omega
private theorem row165 (zg1:ℤ):0<=3+((-1)*zg1+(4*((zg1/4))))\/False:=by omega
private theorem row166 {ze zo zyy:ℤ} (given:(((ze+zo)+(2*zyy))>=0)):0<=ze+(zo+(2*zyy))\/False:=by omega
private theorem row167 {zP zd zg zg1:ℤ} (given:((zd+(2*(min zg zg1)))<=zP)):0<=(-1)*zd+(zP+((-2)*((min zg zg1))))\/False:=by omega
private theorem row168 (zg zg1:ℤ):0<=zg+((-1)*((min zg zg1)))\/False:=by omega
private theorem row169 (zh zi zm ztheta:ℤ):0<=((max 0 (((ztheta-((zm+1)/2))-zh)-zi)))\/False:=by omega
private theorem row170 (zl:ℤ):0<=1+((-1)*zl+(2*((zl/2))))\/False:=by omega
private theorem row171 {zY zZ zg zw zx zyy:ℤ} (given:((((-(zx%2))-zY)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))):0<=zx+(zY+(zw+((-2)*((zx/2)))))\/0<=zg+((-1)*zyy+(zY+((-1)*zZ+(zw+((-2)*(((zg-zyy)/2)))))))\/False:=by omega
private theorem row172 {zP zR zd zg zg1 zl zo zphi:ℤ} (given:((((((2*zR)+zP)-zd)-(2*zg))>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/(((((2*zR)+zP)-zd)-(2*zg))>=(2*zphi)))):0<=zo+(zl+((-1)*zd+((-2)*zg1+(2*zR+(zP)))))\/0<=(-2)*zg+((-1)*zd+(2*zR+(zP+((-2)*zphi))))\/False:=by omega
private theorem row173 {zY zZ zg zw zx zyy:ℤ} (given:((((-(zY%2))-zx)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))):0<=zg+((-1)*zyy+(zY+((-1)*zZ+(zw+((-2)*(((zg-zyy)/2)))))))\/0<=zx+(zY+(zw+((-2)*((zY/2)))))\/False:=by omega
private theorem row174 (zx:ℤ):0<=zx+((-2)*((zx/2)))\/False:=by omega
private theorem row175 (zY:ℤ):0<=zY+((-2)*((zY/2)))\/False:=by omega
private theorem row176 {zH zP zR za zb zd zi zk zl zo zs zw zz:ℤ} (given:((((((((((((((38*zk)-(21*zl))-(43*zs))+(17*za))-(10*zd))+(24*zo))-(17*zz))+(130*zi))-(8*zb))+(38*zP))-(31*zR))+(21*zH))+(32*zw))>=0)):0<=130*zi+((-17)*zz+(17*za+(24*zo+(38*zk+((-21)*zl+((-10)*zd+((-31)*zR+((-43)*zs+((-8)*zb+(21*zH+(38*zP+(32*zw))))))))))))\/False:=by omega
private theorem row177 {zH zP zR za zb zi zk zl zo zs zw zz:ℤ} (given:(((((((((((((21*zk)-(8*zl))-(22*zs))+(8*za))+(5*zo))-(8*zz))+(70*zi))-(13*zb))+(10*zP))-(12*zR))+(33*zH))+(13*zw))>=0)):0<=70*zi+((-8)*zz+(8*za+(5*zo+(21*zk+((-8)*zl+((-12)*zR+((-22)*zs+((-13)*zb+(33*zH+(10*zP+(13*zw)))))))))))\/False:=by omega
private theorem row178 (zx:ℤ):0<=1+((-1)*zx+(2*((zx/2))))\/False:=by omega
private theorem row179 {zP zR zT za zb zd zi zk zl zs zw zz:ℤ} (given:(((((((((((((12*zk)-(4*zl))-(10*zs))+za)+(4*zd))-zz)+(49*zi))-(8*zb))+(4*zP))-(2*zR))+zT)+(2*zw))>=0)):0<=49*zi+((-1)*zz+(za+(12*zk+((-4)*zl+(4*zd+((-2)*zR+(zT+((-10)*zs+((-8)*zb+(4*zP+(2*zw)))))))))))\/False:=by omega
private theorem row180 (zU zx:ℤ):0<=1+((-1)*zx+((-1)*zU+(2*(((zx+zU)/2)))))\/False:=by omega
private theorem row181 {zU zw zx:ℤ} (given:((-((zx+zU)%2))<=zw)):0<=zx+(zU+((-2)*(((zx+zU)/2))+(zw)))\/False:=by omega
private theorem row182 (zY:ℤ):0<=1+((-1)*zY+(2*((zY/2))))\/False:=by omega
private theorem row183 (zg zyy:ℤ):0<=1+((-1)*zg+(zyy+(2*(((zg-zyy)/2)))))\/False:=by omega
private theorem row184 {zP zR za zb zd zi zk zl zs zw zz:ℤ} (given:((((((((((((7*zk)-(3*zl))-(6*zs))+(1*za))+(3*zd))-(1*zz))+(25*zi))-(1*zb))+(3*zP))-(2*zR))+(2*zw))>=0)):0<=25*zi+((-1)*zz+(za+(7*zk+((-3)*zl+(3*zd+((-2)*zR+((-6)*zs+((-1)*zb+(3*zP+(2*zw))))))))))\/False:=by omega
private theorem row185 {zP za zb zi zk zl zo zs zw zz:ℤ} (given:(((((((((((5*zk)-(2*zl))-(4*zs))+za)+zo)-zz)+(18*zi))-(4*zb))+(2*zP))+(2*zw))>=0)):0<=18*zi+((-1)*zz+(za+(zo+(5*zk+((-2)*zl+((-4)*zs+((-4)*zb+(2*zP+(2*zw)))))))))\/False:=by omega
private theorem row186 {zH zP zR zd zi zk zl zo zs zw:ℤ} (given:(((((((((((7*zk)-(3*zl))-(6*zs))-zd)+(2*zo))+(24*zi))+(3*zP))-(2*zR))+(2*zH))+(2*zw))>=0)):0<=24*zi+(2*zo+(7*zk+((-3)*zl+((-1)*zd+((-2)*zR+((-6)*zs+(2*zH+(3*zP+(2*zw)))))))))\/False:=by omega
private theorem row187 {zH zP zR za zb zi zk zl zo zs zw zz:ℤ} (given:(((((((((((((5*zk)-(3*zl))-(6*zs))+(4*za))+(3*zo))-(4*zz))+(20*zi))-(1*zb))+(6*zP))-(4*zR))+(2*zH))+(4*zw))>=0)):0<=20*zi+((-4)*zz+(4*za+(3*zo+(5*zk+((-3)*zl+((-4)*zR+((-6)*zs+((-1)*zb+(2*zH+(6*zP+(4*zw)))))))))))\/False:=by omega
private theorem row188 {zR zT:ℤ} (given:(((zR-zT)%8)=0)):0<=(-1)*zR+(zT+(8*(((zR-zT)/8))))\/False:=by omega
private theorem row189 (zg zyy:ℤ):0<=zg+((-1)*zyy+((-2)*(((zg-zyy)/2))))\/False:=by omega
private theorem row190 (zR zT:ℤ):0<=1+((-1)*zR+(zT+(2*(((zR-zT)/2)))))\/False:=by omega
private theorem row191 (zR zT:ℤ):0<=zR+((-1)*zT+((-2)*(((zR-zT)/2))))\/False:=by omega
private theorem row192 (zg1:ℤ):0<=1+((-1)*zg1+(2*((zg1/2))))\/False:=by omega
private theorem row193 (zh:ℤ):0<=zh+((-4)*((zh/4)))\/False:=by omega
private theorem row194 (zh:ℤ):0<=3+((-1)*zh+(4*((zh/4))))\/False:=by omega
private theorem row195 {zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:((((((((((((((38*zk)-(6*zl))-(44*zs))+(10*za))+(22*zd))-(4*zo))-(10*zz))+(131*zi))-(15*zb))+(8*zyy))+(6*zP))-(1*zR))+(4*zv))>=0)):0<=131*zi+((-10)*zz+(10*za+((-4)*zo+(38*zk+((-6)*zl+(22*zd+((-1)*zR+((-44)*zs+((-15)*zb+(8*zyy+(6*zP+(4*zv))))))))))))\/False:=by omega
private theorem row196 (zR zT:ℤ):0<=zR+((-1)*zT+((-32)*(((zR-zT)/32))))\/False:=by omega
private theorem row197 {zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-zz)+(16*zi))-(3*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0)):0<=16*zi+((-1)*zz+(za+(2*zo+(4*zk+((-1)*zl+(zd+((-1)*zR+((-5)*zs+((-3)*zb+(4*zyy+(zP+(2*zv))))))))))))\/False:=by omega
private theorem row198 {zY zZ zg zv zx zyy:ℤ} (given:((((((zg-zyy)-zZ)+zY)-zx)-(zY%2))<=zv)):0<=(-1)*zg+(zyy+(zx+(zZ+(zv+((-2)*((zY/2)))))))\/False:=by omega
private theorem row199 {zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:(((((((((((((74*zk)-(8*zl))-(92*zs))+(24*za))+(38*zd))+(6*zo))-(24*zz))+(265*zi))-(56*zb))+(50*zyy))-(3*zR))+(25*zv))>=0)):0<=265*zi+((-24)*zz+(24*za+(6*zo+(74*zk+((-8)*zl+(38*zd+((-3)*zR+((-92)*zs+((-56)*zb+(50*zyy+(25*zv)))))))))))\/False:=by omega
private theorem row200 {zH zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ} (given:(((((((((((((((67*zk)-(11*zl))-(77*zs))+(18*za))+(38*zd))-(8*zo))-(18*zz))+(234*zi))-(54*zb))+(10*zyy))+(12*zP))-(1*zR))+(58*zH))+(5*zv))>=0)):0<=234*zi+((-18)*zz+(18*za+((-8)*zo+(67*zk+((-11)*zl+(38*zd+((-1)*zR+((-77)*zs+((-54)*zb+(58*zH+(10*zyy+(12*zP+(5*zv)))))))))))))\/False:=by omega
private theorem row201 {zg zv zyy:ℤ} (given:(((zg-zyy)-((zg-zyy)%2))<=zv)):0<=(-2)*(((zg-zyy)/2))+(zv)\/False:=by omega
private theorem row202 {zP zR za zb zd zi zk zl zs zv zyy zz:ℤ} (given:(((((((((((((21*zk)-(4*zl))-(24*zs))+(4*za))+(11*zd))-(4*zz))+(74*zi))-(8*zb))+(8*zyy))+(3*zP))-(2*zR))+(4*zv))>=0)):0<=74*zi+((-4)*zz+(4*za+(21*zk+((-4)*zl+(11*zd+((-2)*zR+((-24)*zs+((-8)*zb+(8*zyy+(3*zP+(4*zv)))))))))))\/False:=by omega
private theorem row203 {zZ zg zv zx zyy:ℤ} (given:((((zg-zyy)-zZ)-(zx%2))<=zv)):0<=(-1)*zg+(zyy+(zx+(zZ+(zv+((-2)*((zx/2)))))))\/False:=by omega
private theorem row204 {zR zT:ℤ} (given:(((zR-zT)%32)=0)):0<=(-1)*zR+(zT+(32*(((zR-zT)/32))))\/False:=by omega
private theorem row205 (zU zx:ℤ):0<=zx+(zU+((-2)*(((zx+zU)/2))))\/False:=by omega
private theorem row206 {zU zx:ℤ} (given:(((zx+zU)%2)=0)):0<=(-1)*zx+((-1)*zU+(2*(((zx+zU)/2))))\/False:=by omega
private theorem row207 {zP zR za zb zd zi zk zl zs zv zyy zz:ℤ} (given:(((((((((((((161*zk)-(26*zl))-(188*zs))+(42*za))+(86*zd))-(42*zz))+(568*zi))-(68*zb))+(68*zyy))+(18*zP))-(6*zR))+(34*zv))>=0)):0<=568*zi+((-42)*zz+(42*za+(161*zk+((-26)*zl+(86*zd+((-6)*zR+((-188)*zs+((-68)*zb+(68*zyy+(18*zP+(34*zv)))))))))))\/False:=by omega
private theorem row208 (zP zd:ℤ):0<=zd+(zP+((-2)*(((zP+zd)/2))))\/False:=by omega
private theorem row209 {zP zd:ℤ} (given:(((zP+zd)%2)=0)):0<=(-1)*zd+((-1)*zP+(2*(((zP+zd)/2))))\/False:=by omega
private theorem row210 {za zb zd zi zk zo zs zz:ℤ} (given:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-zz)+(50*zi))-(2*zb))>=0)):0<=50*zi+((-1)*zz+(3*za+(2*zo+(15*zk+(6*zd+((-20)*zs+((-2)*zb)))))))\/False:=by omega
private theorem row211 (zR zT:ℤ):0<=1+((-1)*zR+((-1)*zT+(2*(((zR+zT)/2)))))\/False:=by omega
private theorem row212 (zR zT:ℤ):0<=zR+((-1)*zT+((-16)*(((zR-zT)/16))))\/False:=by omega
private theorem row213 {zU zY zg zw zx zyy:ℤ} (given:(((-(((zx+zY)+(zg-zyy))%2))<=zw)\/(((zU-zY)-((zg-zyy)%2))<=zw))):0<=zg+((-1)*zyy+(zx+(zY+(zw+((-2)*((((zx+zY)+(zg-zyy))/2)))))))\/0<=zg+((-1)*zyy+(zY+((-1)*zU+(zw+((-2)*(((zg-zyy)/2)))))))\/False:=by omega
private theorem row214 (zY zg zx zyy:ℤ):0<=1+((-1)*zg+(zyy+((-1)*zx+((-1)*zY+(2*((((zx+zY)+(zg-zyy))/2)))))))\/False:=by omega
private abbrev input0 (za ze zi zm:ℤ):Prop:=(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0))
private abbrev input1 (za zh zo zy:ℤ):Prop:=((za+zh)=((2*zo)+zy))
private abbrev input2 (zi zk zm:ℤ):Prop:=(zk>=((2*((zm+1)/2))-(2*zi)))
private abbrev input3 (zi zl zm ztheta:ℤ):Prop:=(zl<=((max 0 ((2*zm)-ztheta))+(2*zi)))
private abbrev input4 (zR za zi zm ztheta:ℤ):Prop:=(((ztheta-zm)<((zm+1)/2))->((((ztheta-zm)-zi)-za)=(2*zR)))
private abbrev input5 (zR za zi zm ztheta:ℤ):Prop:=(((min ((zm+1)/2) (ztheta-zm))-zi)<=(za+(2*zR)))
private abbrev input6 (za ze zh zi zm zpi:ℤ):Prop:=(zpi=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))
private abbrev input7 (zT zpi:ℤ):Prop:=((4*zT)>=((-zpi)-1))
private abbrev input8 (zR zT zf zg1 zpi zs zzd:ℤ):Prop:=((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zf)-(4*zT))))))
private abbrev input9 (ze zf zg zg1 zy:ℤ):Prop:=((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zf=(if (zg1>0) then 1 else 0))))
private abbrev input10 (zT zi zk:ℤ):Prop:=(((zT+zk)+(3*zi))>=0)
private abbrev input11 (zR ze zpi:ℤ):Prop:=((4*zR)>=(((-zpi)-1)+ze))
private abbrev input12 (zQ zR za ze zg zi zm zo ztheta:ℤ):Prop:=(((((zo+zg)-za)-zR)-(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)
private abbrev input13 (zg zyy:ℤ):Prop:=((zg=0)\/(zyy=0))
private abbrev input14 (zH zR za zk zx:ℤ):Prop:=((2*zx)=(((zk+(4*zH))-(2*za))-(4*zR)))
private abbrev input15 (zR zY za zg zl zo:ℤ):Prop:=((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))
private abbrev input16 (zR zT zU za zg zo:ℤ):Prop:=(zU=((((zo+(2*zg))+zT)-za)-(2*zR)))
private abbrev input17 (zY zx:ℤ):Prop:=((zx>=zY)\/(zx>=0))
private abbrev input18 (zY zx:ℤ):Prop:=((zY>=zx)\/(zY>=0))
private abbrev input19 (zY zx:ℤ):Prop:=((zx<=0)\/(zY<=0))
private abbrev input20 (zU zY zZ:ℤ):Prop:=((zU>=zZ)\/(zU>=zY))
private abbrev input21 (zU zY zZ:ℤ):Prop:=((zZ>=zU)\/(zZ>=zY))
private abbrev input22 (zU zY zZ:ℤ):Prop:=((zY>=zU)\/(zY>=zZ))
private abbrev input23 (zg1 zzd:ℤ):Prop:=((zg1=0)\/(zzd=0))
private abbrev input24 (zd zi zzd:ℤ):Prop:=((-zi)<=(zd+(2*zzd)))
private abbrev input25 (ze zg zy zyy:ℤ):Prop:=((ze>=(zy-(4*zyy)))\/(ze>=(4*(zg-zyy))))
private abbrev input26 (ze zg zy zyy:ℤ):Prop:=(((zy-(4*zyy))>=ze)\/((zy-(4*zyy))>=(4*(zg-zyy))))
private abbrev input27 (ze zg zy zyy:ℤ):Prop:=(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(zy-(4*zyy))))
private abbrev input28 (ze zf zg1 zzd:ℤ):Prop:=(((4*(zg1-zzd))>=ze)\/((4*(zg1-zzd))>=(zf-(4*zzd))))
private abbrev input29 (zQ za ze zg zi zm:ℤ):Prop:=((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ))))
private abbrev input30 (zP zR zg zh zi zm ztheta:ℤ):Prop:=((((zg-zi)-zR)-(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2))<=zP)
private abbrev input31 (zP zd zg zg1:ℤ):Prop:=((zd+(2*(min zg zg1)))<=zP)
private abbrev input32 (zP za zb zd zi zk zl zo zs zz:ℤ):Prop:=(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-zz)+(28*zi))-(6*zb))+(3*zP))>=0)
private abbrev input33 (za zd ze zg1 zi zm zo zyy:ℤ):Prop:=((zm>0)->((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))<=((((((2*(zd+(2*zg1)))+(2*zyy))+za)+ze)-zi)-zm)))
private abbrev input34 (ze zf zg1 zzd:ℤ):Prop:=((ze>=(zf-(4*zzd)))\/(ze>=(4*(zg1-zzd))))
private abbrev input35 (ze zf zg1 zzd:ℤ):Prop:=(((zf-(4*zzd))>=ze)\/((zf-(4*zzd))>=(4*(zg1-zzd))))
private abbrev input36 (zP zd zf zy zyy zzd:ℤ):Prop:=(((zy-(4*zyy))>=(zf-(4*zzd)))\/((zy-(4*zyy))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))
private abbrev input37 (zP zd zf zy zyy zzd:ℤ):Prop:=(((zf-(4*zzd))>=(zy-(4*zyy)))\/((zf-(4*zzd))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))
private abbrev input38 (zP zd zf zy zyy zzd:ℤ):Prop:=(((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zy-(4*zyy)))\/((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zf-(4*zzd))))
private abbrev input39 (zphi zs:ℤ):Prop:=(zs=(max 0 (-zphi)))
private abbrev input40 (zR zT zg1 zphi zzd:ℤ):Prop:=(((zzd+zR)>=(zg1+zT))\/((zzd+zR)>=zphi))
private abbrev input41 (zR zT zg1 zphi zzd:ℤ):Prop:=(((zg1+zT)>=(zzd+zR))\/((zg1+zT)>=zphi))
private abbrev input42 (zR zT zg1 zphi zzd:ℤ):Prop:=((zphi>=(zzd+zR))\/(zphi>=(zg1+zT)))
private abbrev input43 (zP zT zd zl zo zphi zyy zzd:ℤ):Prop:=((((((-zl)-zo)+(2*zzd))-(2*zyy))>=((((2*zT)+zP)-zd)-(2*zyy)))\/(((((-zl)-zo)+(2*zzd))-(2*zyy))>=(2*zphi)))
private abbrev input44 (zP zT zd zl zo zphi zyy zzd:ℤ):Prop:=((((((2*zT)+zP)-zd)-(2*zyy))>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/(((((2*zT)+zP)-zd)-(2*zyy))>=(2*zphi)))
private abbrev input45 (zP zT zd zl zo zphi zyy zzd:ℤ):Prop:=(((2*zphi)>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/((2*zphi)>=((((2*zT)+zP)-zd)-(2*zyy))))
private abbrev input46 (zP zR zd zg zg1 zl zo zphi:ℤ):Prop:=((((((-zl)-zo)+(2*zg1))-(2*zg))>=((((2*zR)+zP)-zd)-(2*zg)))\/(((((-zl)-zo)+(2*zg1))-(2*zg))>=(2*zphi)))
private abbrev input47 (zP zR zd zg zg1 zl zo zphi:ℤ):Prop:=(((2*zphi)>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/((2*zphi)>=((((2*zR)+zP)-zd)-(2*zg))))
private abbrev input48 (zP zd zg zg1 zyy zzd:ℤ):Prop:=(((zP-zd)>=(2*(zg+zzd)))\/((zP-zd)>=(2*(zg1+zyy))))
private abbrev input49 (zP zd zg zg1 zyy zzd:ℤ):Prop:=(((2*(zg+zzd))>=(zP-zd))\/((2*(zg+zzd))>=(2*(zg1+zyy))))
private abbrev input50 (zP zd zg zg1 zyy zzd:ℤ):Prop:=(((2*(zg1+zyy))>=(zP-zd))\/((2*(zg1+zyy))>=(2*(zg+zzd))))
private abbrev input51 (za zb zi zk zm:ℤ):Prop:=(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi))))
private abbrev input52 (zR za zb zk:ℤ):Prop:=(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0))
private abbrev input53 (zP zR zd zg zg1 zl zo zphi:ℤ):Prop:=((((((2*zR)+zP)-zd)-(2*zg))>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/(((((2*zR)+zP)-zd)-(2*zg))>=(2*zphi)))
private abbrev input54 (zY zZ zg zw zx zyy:ℤ):Prop:=((((-(zx%2))-zY)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))
private abbrev input55 (zY zZ zg zw zx zyy:ℤ):Prop:=((((-(zY%2))-zx)<=zw)\/(((zZ-zY)-((zg-zyy)%2))<=zw))
private abbrev input56 (zH zP zR zd zi zk zl zo zs zw:ℤ):Prop:=(((((((((((7*zk)-(3*zl))-(6*zs))-zd)+(2*zo))+(24*zi))+(3*zP))-(2*zR))+(2*zH))+(2*zw))>=0)
private abbrev input57 (zP zR zT za zb zd zi zk zl zs zw zz:ℤ):Prop:=(((((((((((((12*zk)-(4*zl))-(10*zs))+za)+(4*zd))-zz)+(49*zi))-(8*zb))+(4*zP))-(2*zR))+zT)+(2*zw))>=0)
private abbrev input58 (zP za zb zi zk zl zo zs zw zz:ℤ):Prop:=(((((((((((5*zk)-(2*zl))-(4*zs))+za)+zo)-zz)+(18*zi))-(4*zb))+(2*zP))+(2*zw))>=0)
private abbrev input59 (zP zR za zb zd zi zk zl zs zw zz:ℤ):Prop:=((((((((((((7*zk)-(3*zl))-(6*zs))+(1*za))+(3*zd))-(1*zz))+(25*zi))-(1*zb))+(3*zP))-(2*zR))+(2*zw))>=0)
private abbrev input60 (zH zP zR za zb zi zk zl zo zs zw zz:ℤ):Prop:=(((((((((((((5*zk)-(3*zl))-(6*zs))+(4*za))+(3*zo))-(4*zz))+(20*zi))-(1*zb))+(6*zP))-(4*zR))+(2*zH))+(4*zw))>=0)
private abbrev input61 (zH zP zR za zb zd zi zk zl zo zs zw zz:ℤ):Prop:=((((((((((((((38*zk)-(21*zl))-(43*zs))+(17*za))-(10*zd))+(24*zo))-(17*zz))+(130*zi))-(8*zb))+(38*zP))-(31*zR))+(21*zH))+(32*zw))>=0)
private abbrev input62 (zH zP zR za zb zi zk zl zo zs zw zz:ℤ):Prop:=(((((((((((((21*zk)-(8*zl))-(22*zs))+(8*za))+(5*zo))-(8*zz))+(70*zi))-(13*zb))+(10*zP))-(12*zR))+(33*zH))+(13*zw))>=0)
private abbrev input63 (zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-zz)+(16*zi))-(3*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0)
private abbrev input64 (zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=(((((((((((((74*zk)-(8*zl))-(92*zs))+(24*za))+(38*zd))+(6*zo))-(24*zz))+(265*zi))-(56*zb))+(50*zyy))-(3*zR))+(25*zv))>=0)
private abbrev input65 (zP zR za zb zd zi zk zl zs zv zyy zz:ℤ):Prop:=(((((((((((((21*zk)-(4*zl))-(24*zs))+(4*za))+(11*zd))-(4*zz))+(74*zi))-(8*zb))+(8*zyy))+(3*zP))-(2*zR))+(4*zv))>=0)
private abbrev input66 (zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=((((((((((((((38*zk)-(6*zl))-(44*zs))+(10*za))+(22*zd))-(4*zo))-(10*zz))+(131*zi))-(15*zb))+(8*zyy))+(6*zP))-(1*zR))+(4*zv))>=0)
private abbrev input67 (zH zP zR za zb zd zi zk zl zo zs zv zyy zz:ℤ):Prop:=(((((((((((((((67*zk)-(11*zl))-(77*zs))+(18*za))+(38*zd))-(8*zo))-(18*zz))+(234*zi))-(54*zb))+(10*zyy))+(12*zP))-(1*zR))+(58*zH))+(5*zv))>=0)
private abbrev input68 (zP zR za zb zd zi zk zl zs zv zyy zz:ℤ):Prop:=(((((((((((((161*zk)-(26*zl))-(188*zs))+(42*za))+(86*zd))-(42*zz))+(568*zi))-(68*zb))+(68*zyy))+(18*zP))-(6*zR))+(34*zv))>=0)
namespace AgB
private def atI :ℕ:=(_x2 _hS 826 0xa7926270538a694c2965289b94929051ca31452881ec3a8770ea0041503c0780b0020040080a00680f01a02c038050060740f81d006014038050060340780d006648cb196004008358020d863cc68020da014350760ec1ec04008010730058860100700e01c0380500a0143b22740514d134218431561162344788d1165744208402a0380700a0140d81b03a0740f81f08117e204038050160305a88b11a5ac0500600c06c4608c00200c0000000000c0b 45 0x8030060040080f01e004008030060040080700c0080100283c0780f07a0cc004018670ca0080300600c018018030020040780f0020040180280301c0086b)
private def atoms:At:=p77Pick p77GAt 11 8 0 204 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 8 0 204 atI
private def clauses:DB:=(b 121 (b 106 (b 99 (b 95 (b 93 (p77PickU 9 7 0 93 0x184c1602fd7cbd5e2ed74b95c2dd44a14f2210a8440a00fe7e3e9f0f67a3b9d8ea74389c0de6e31184c05f2f174b85a2c15ca85228940984b1e8f0763a1a0c4602f170b454291309448210e870361a0c8602e160a8502210078381a0c0582812080381408030100400) (b 94 (l 0x982402) (l 0xf83c02))) (b 97 (b 96 (l 0x1003c02) (l 0x1184402)) (b 98 (l 0x1404e02) (l 0x1605602)))) (b 102 (b 100 (l 0x1986402) (b 101 (l 0x1b06a02) (l 0x1c06e02))) (b 104 (b 103 (l 0x1c86e02) (l 0x1f87c02)) (b 105 (l 0x2007c02) (l 0x2087d02))))) (b 113 (b 109 (b 107 (l 0x1f47f02) (b 108 (l 0x2188402) (l 0x2208402))) (b 111 (b 110 (l 0x2288502) (l 0x2148702)) (b 112 (l 0x8e2300303) (l 0x902300303)))) (b 117 (b 115 (b 114 (l 0x922300303) (l 0x942300303)) (b 116 (l 0x2b0aa02) (l 0x2c87c02))) (b 119 (b 118 (l 0x2d87c02) (l 0x320c602)) (b 120 (l 0x330ca02) (l 0x340ce02)))))) (b 135 (b 128 (b 124 (b 122 (l 0x350d202) (b 123 (l 0x360d602) (l 0x3688402))) (b 126 (b 125 (l 0x398e402) (l 0x3c8f002)) (b 127 (l 0x4190402) (l 0x4390c02)))) (b 131 (b 129 (l 0x4511202) (b 130 (l 0x4580c02) (l 0x4691802))) (b 133 (b 132 (l 0x4791c02) (l 0x4892002)) (b 134 (l 0x4992402) (l 0x4a92802))))) (b 142 (b 138 (b 136 (l 0x4b92c02) (b 137 (l 0x4c93002) (l 0x4d93402))) (b 140 (b 139 (l 0x4e93802) (l 0x5013e02)) (b 141 (l 0x5214602) (l 0x5314a02)))) (b 146 (b 144 (b 143 (l 0x5414e02) (l 0x5515202)) (b 145 (l 0x5715a02) (l 0x5815e02))) (b 148 (b 147 (l 0x5916202) (l 0x5a16602)) (b 149 (l 0x5b16a02) (l 0x6303336d735dd7906)))))))
private def derDB :DB:=let p:=p77Cl32 9 511;(b 406 (b 278 (b 214 (b 182 (p 150 32 0x1613a6e5fff429b94a0b431bff0d72c92c107636c1633410454d850557f820b1176f820ae5b021c98705caf1d08400472e14d7062188ff8665fe13d29030c56450d104349830010413c1447ffaa28b3f7199e628b0222ba24ff24f8f3ccc5e61df35117450134184cffac61fb868a22a639cc082e8370705a5e1902e3e32619077ddec3851271687018de19068128f8721759786e15052461cbb67024380760bdb8129fe282282896c0d028958703881c33534f0c948aa5e1c1ccb9e3c1c5663b828e2d70e1fd81027c18d041039ce0d4e9ffc10304f1cc30a604e1e70cc426864bff88083ba024b83e408141300810a6cc94e0ac3de19aedeb21a1b3b846) (p 182 32 0xf9e049d9b40fd96794608a0127b63f8830cb8e92c124e604fff21fff210c241fdca8618a189a8c787053d8d00dc8bff8adb4b464a83301c14f62404fc544cc48110a6e9918e1c683123d29935c1d4e3d8111c657692622403e757dec484200aebe890109c54851210c4a630a240715de1c470b470c9535c3271ebe35577e3202280cc7c390caac43700e0c850e434054ac3948d51f86aa652310e0365c32359b0c82ad2f0ddd93a121c2067f0cd058f866463e1919a5864)) (b 246 (p 214 32 0x2cfe428fc42073db9019c81847ff086234cd754463a8d7538e27c2792409637e513c43c630561fcbde538fc232149d0ff99dfc4c7de88fd715310109109f8bc550723d927e939c61ff888700ae5085234b42b19fd950410f70513fa278ec0900a85fec7be49f907f88fc19d834dbe6aa20239a6bff13d00b7c99a8c7c6bea8a02c6d5a69f841a58aff251497f19c714955746901ad07160163040b5020c78b0727283121ce72ee00b0572c22023811a40c40998d26050f57b43edf08808a23fe2da73023a03be0d3ff19813bbc1bb7e192030600f03026ce70443917cb0d9ff978e653021f5bb05d600b065c294e08b07c45819e2d8b325c1402fc81322c08b2e2c90692b4e704807c074d1ccc680533e6a3241f009794189c7d4e404a34e48b5e448f11f884fccd4064c63e501df138f9414ff4cd42e4c906380036e340950a54c7058a99a0658b022c200060443066250704400a7e32a64bf09f8acb9c80c3076c18a0f301ad25c106460801c5778721c1024942b1b0432181a07fa3fc4c83ee74e8e5013f2c3530df8c8989b68) (p 246 32 0x47bc18311c1cfe98788691bc8ec4257817b445084eab4209003a447c11d022bf00d24db521397c920c39818698e49fc93f9238f318a9040358718e186ab0a11066528ea14bff3738c243f8cfe8a863eec9a20070314b018726246810e83830263a3a33f50f9f0189afcdd14063090634836020fb3a665b86c9f8121770630c465a83202408f224340057e78800cfb426152cf0d06045e0b978720cd0402c289049aee0bb8478c6091fc89dfc063f3194c2d015e3902ba19030c0c220101ac5f911d1cb4f788452548301120120ff507b4e063dce9d1ec4be48613f53351356d028a9f038c0ce3c0e1910a441853dc150fc3a036e66884e454070afa12d4ab2867a17f2f00822ab0d7bc331818107f897e4cc3e49f342a4180af838dc986fc6465b4043ff001b7248444ff4f529ca0c420405e56dce5295645fbc690acaaa86238431e99fe11de3d3b9093b46979f23600a30baa025f5c8c8ff684690d4a7b87fe11cfd2598da14b4a))) (b 342 (b 310 (p 278 32 0xd9f01c321160131b1690ddb410c5217eb1243fc17c31c94d814c3a958cabf08dd428c38157c4832fd3504e81fe89f135317a1afecb406e1c15432503f83b9960a2ba68a1a2c084378d1e21868e951f11010c7f0f05bb16185310f60c571cb108ca67f8ea28ff03c483622e2b325c15cda65c42071597f267f1511c1ca462022c170948c2e1c582491c7b4b642385249a530ce6242385c2808b008d72040d99a0831b0a4cb70c5ef460c77e19c107343f8880a4a30300c58b0100db2387d1612eb00262240520a978720b7009ddb890d6a077d11ca9ea986ea2330643943d02a62fd6e3b821327c8c062484e911e2202e80df447490602be890) (p 310 32 0x8c937fe1be796b848afc50c535813527fce7781867aa7185b02f1f22e7887c7307404597061428d2ba47836e264a706150704295faca143fee30bca505b25b0c541ff88e6fb08a49ac29988fc7b06404e7ff947d20fc0fa19fe5194d5042bba9fd617ecd04f28c188142c33a91fe0d1852224b705ec5be26b3df1d0102200811a0fb9906f56e30a14e714426d7dec48050dbad47e29823262d347fc5600bf58a3c9ef8e61b8d1fc340485dc2c07045805d8005496d4580038a6ca5e21194867866b065203c94afc560e67e1102461c0d466efa3406ece54ef1501644fd8b07c5404a20bc88e0900784501d3e0d01bc3853fc5406109faabff15023c0f54ac66afd0a30dc41f214482dfd2aa86f20fc5bf084e36c46108b7e43f95ab4cc6a2822885864df0da083786aae41411118a1aa48218a08a1bac)) (b 374 (p 342 32 0x251154955851a23a687d8048fd0831614a704e16bff8c6f9c1b978878c6e8a7d89f24fe29b6cd72e608aa870860921827303500cf0dc3eda60a01079e0a01ef108b01120138603d4bba9df1de490aa81f0327887e487e21f373531016ce0dcbc43c830504e90567f927005db68209ac3d26f20df5b6f87792518a433d43cd20fae926086fd89f24fe2982012710a238206e81025313b1dc1009388511c1ef9e0a01a4863870e34081072c08312741a9068b868260866a4ff1e348425ff698c0b87c45be4ffb5133193135011012f2a66b19bfe73ac610bee720fc6579429184e17951d42267ff131d7d14197ce40420904161fd2780019d0ab860961a2c0c2a6bf84792bc3b410e6810fe2df8d250447f4bfda1396a133688a146d1eca188c6ba8ac8661fd52df8430c408d25f5d125160d23e611f217e140a7d444069e272a6920280beb9192fe313fd627fa0a808fa51b465a942d5b6a) (p 374 32 0x6d72ba30c49b78e194f0218639288e3a2b32e9cf953e148c23890a089201458912049dba246381521cf734223fbc854f852308e25a9602ef95f794bcf55ccd423f2720317f94be17dc55043900e7c0f82913e12e0993f444fde16dc750402411b84706054907143fe7154842068a26a68302321fde934fc2000c7b18d619a0a082c8bccf08e3103ffcb5414473d8132ebfef058210fd29094c5150ff03e88377c6504688fffec80a41fc32c529811ffb72e8990fd35f8215f1c83410343fc065c4e3f08c8504400f5330ede9084bbf1cffa11a4a311fe8c5d5b2a425abda7fa00b7f496a0cc01f8917f0e3e4001b0453434413c55c355899cc6db967e21fe4a22084a0117f94e53504480bcab8ac66ffa4a7a846a410c3ff9471285a52baa2611b350bfad99a7f646c441fefc0e3bf530afbc99a8c280814ca3f97c871820ef0822849070868a8c489b8649e49e390ef81de68cf92d907f50c14d104337907d34904ddfe01b27b0a26de020bba423403c4087020c2e14bb41852dc7de07b8048a19150a4b86433d43cd20fae9260b07f92f24fe298228e78a4a6586d96083cc6cfa0864af0862821821b6c)))) (b 534 (b 470 (b 438 (p 406 32 0x29839f3853e2c8307002dcac7f942d194a2952ffc60e6bf8ea09e7f62e0c74261532584d6ef0ef247304402b2ab029023b8322766abf21d784fc94056474e8ae46304559b7e867920c1e1a63031656340c46e401944cc680aa97fd2fee320987fe2ae320897c208c2319c3c16a524fc8ce0f6e872b011600aec2413762c04042c0f5e45808158482e484052f9100adb8159774523974c78640908131d2ff15821002a0b7a2c1e408e20ccc582c5d0ee210280bcddf0166109c85f127ce37f947318c2338d752a598afd54c33e6df13d0ffcbea85bd0cc42be3a26aea1e61fe4445957e11c5cc31411a0c0d5064409316e21a6122429ee296e4e0cbc53047e1320030b23141a70a5b8253bcbd2947778e7e112ff253f8da30bca5194232b6a) (p 438 32 0x269e11373cd101e0ae0ab43959e6608e10de296e966e11abca5143808023d2bfe0ad52fc292e327e00afcf18618a2e173e6b2764f161454e991d2bf96c188073f2829c339b214284150814a6c186441961819116991ffa681ff261f3d33901305ebef82a420c82510a768d371f4655b2a5a5a29fa05c034697af39395a03a0058229e28248e39ac0d92c5ac2b0504544131831264895c09b286982633537020b45d0a0ca92e0a8bc4eee74ebe25fcc2d11c40613a4124023c1932dcb285ef17fcc44f9ee318c7e48ff1ed0a4a4c184c8c7e3ffa183385b980023cfb9b23156504ea08c351d464df8ad52845bf80166bf8d55069e472650b8c470487f821da19ec0c7d6e41bc3824184185382243811e340970a47999470c0a702251705914dffa3aab7ca60c296c16131918fa947c4df6c6837e26f402e5917ff039ba80ac3c8ff763ff50afbe6148)) (b 502 (p 470 32 0xbc7749b84886c82e0fa0b036adff45bf45606c02e3bd36f2700783382c2fe62c06bd1983213bf86ab0d885964881d9e9cc20682ad0ba77188754f2cd7ca540fd86fd0ff2e6a91cbd4c814202b04f23970e3b712ec8f678e1038ad821cf14047833e072850694b863c040f741cb5918448f54ab97a0978c21d708dbff6df6f581fa4b031b66a27f6473881fffe94c3ef24abfd208698c42401d80a98238e2824acc0c01b6ce2d080c507fc5381239a707224da4809c38324f95931837a1323438465e76c813774d8d824b874d708815ee967f6434981ce209657072311635c28b8386991e0f0a20b82120ff6bfb9d3a2be9b96487fc4d0054d9448820fa82ee1e63295835cac7f942d192a) (p 502 32 0x5e0f8f0b09403c1e1c1507040048225c4974d44be67df27fc15da9ec83fc7fe7a3041ce42c14b8310488333a6df8922ec7fd25d350c14268cb749a3c76e1ddce0c02287917aec08211347850a2e5993dd93064120869c111c1823fc2a143437d21c44be47823812784ec208469c58bee5b820178fca7d58d0a0810b0bc4d77e002eb9ba4614838f06474c7c6c277dcc20fea509e262a07e636e08ae1cb2708d14171579102adf725910873e7013228720d94190c080123c19f0396b920426b930a7b9241a450c4387100290cfcb37114480794180ed80e40964119c1d31c38e103b70ee))) (b 598 (b 566 (p 534 32 0x6387e06880f0271ca44e0705f28300dbbe1e03c15c78fd7b521862811062c93f230f603cbd8e9d96c2df834fc351802c888224372162d683057202f377cd308ca42f893e71bfee119c2338d556e05c7d9b827152518222c486b0881b81f633a002e7922252b157301e10e1ba5bfc904bbdfec1c8c2d8e1a4e5dfb6b979e671f98a15194608cf161fa913162d1c11dc271edf2f0575c4a8505d48013936414e0dc3b90a5d01121007a37f8d3e243992100a71dc020aabf8970486072e3b708e238b4e8c1201f4100e0e6e160be6e601f457040a32e6c4c3a61068f580de9ae) (p 566 32 0x44c1216f35433511e82052efeca0de97be0aad6d5afc755b8213873ffc3d0c1191af3d2d6f120e62fb21c1f32784e08f2a67d3dfc9cfc860a08a6827a67b65fb1b522e2944efd26469708d3c016d5b857140994a7ec481ae68610f281d4c525ceee9503a96411dd200c2300ca360ca380ca001847c195b030fc0bac8187d05c23e84e87060112f2006e85824fa1c82871e946e1030030b224104539d0a0c037c3bb822382adda642ca10ee092e)) (b 630 (p 598 32 0xa3460e8c9c2c074dca0a70aed54f0a05327e33f3c618628b85cf98ca21518fd53670ee25d5f4c9e2bbf360656a0656d065240c2c80cbc81878830870612a0658b0658c065140c210185941906741816e48f6e4bf8ac870027050a046810a7558b3b0eb811cf87a0e08ad8a727090293446d870091522da0090820b8e0438d033c3e734207bb0704d714060d9091c4146804d7343092075314871d86b2cca08b0) (b 662 (p 630 32 0xa88320c40e1f9071093c17060e0c83ec7ea993c574a0309d0329c832c4032db061400653f065c0176f05c287f343092075ad0614e928326a88e739e0902148b197ab5ee230937ef3e70068eff548585041cd520c6e5030c4cf29c13f51a1c1c75071cf6e19c981569486621f8e7e51fc0063f84693a4a4e4c194474077c14d3bf8125a8da49ac1a106b29e83ca8d0dc0b82153c754ac661fa5e918eff5d8c69ad4295d47cea414111c528f94d161e676473b604722fe7b141dceec7d0783ba74b8208d0458288da4ed890) (p 662 22 0x41819414194301943c194f030880bb202ea7032a883299b3930786bd446ff82cf550efea9a48ad032d8061ae0c3501869830c98329c06080fce2acf0d0c767ace05002d048fc22000f1a6ab4531d7de04e))))))
private def mkDB:DB:=b 150 (p77MapMask clauses) derDB
private def thDB:DB:=(b 310 (b 214 (b 182 (p77Rp32 9 150 32 0x8db04020a5d345423200804020c0500412010487c3a0a0080414763e898022a080041201 0x5e5e964085e2f2592c9640934eeef888cc333733812462d0ca0432190c9349a2c143e1292522009123060c19325d7bb3264ccd012419932644026c778395900b09152e50a141c3079114005151c2860c10204a63a5a900509172850a010000037120070e8828519321020c182041d74a501249e79e34d1770145093cf3471c618820cdb3c92c960118602608812055c0040129800809821827f0a0428102040050008100000001dfc2810a0008102140021e0c0000000edb24f20a19d8200040234081204) (p77Rp32 8 182 32 0xcce322714080a230c0d0a080a080101011309010c09070a0908010901090101 0x361e5cbc0494446c606c60ac4ca4a45050546ca45460b44c4444510c821b00f0481bb000000236000262405fdf003c13c1260901614058421fa240980902858240a0902408)) (b 246 (p77Rp32 9 214 32 0x8737db0e6a6cf28d3ca340824b36b03dace60603c18bc68819bcc305ad014ae5730d6af9 0x12e024a285252227a265e2e56269aee9a292a8e464602cb422a8e223e2a2a56222287f4a8c0a5033c59452a5091464489f02ac0940e04ca11040c91223cefe951814a043af28a54a13e05581281d1912204ca34220819223cefe951814a0438b28a548f464489f02ac0940e8c891021d18f0e1c88f3b5efe3880a3881a0392e258963b8761d80a1b0281b02e3e844110fa11044111163b8263d9160986a06a9bf8e23580a3881a478ee1d8761b80a410444102e3e844110fa110441107e3b8bed58966b86a1ea9bf8e23580a3881a478ee1d876029042f1040b8fa110443e844110441f8ee2fb560e85a6b8061a802a6fe388d6028e20691e1f0fa3e8be2f81a4581a1f0ee1d876028460b8963b8be0e85a258061a802a6fe388d6028e20683e1f0fa3e84e3786e1b8be069160687c3b8761d80a1382e098ee138260986a02a9c730814e23e3e9f45a160b1f47c93249246a0904aa4f23b0fa4c121f0f8d46a97257f19600917162c3060c18b161c0179a5e3cb531e3c4083a5c049468bc5c5c101011986c6db80558b158586d5858584444690b38f2e024a5252522ebe3636ae26228282566652064098560606222284ba98094929494948197af999983948988a0a0959990261581818888a16c7620fc1e59500480952a0c70e2a0c014282871402285012e204083a59500480942850a952850a181c3951800287011428097102041d2f1a2811c1f1f1f00801f9f01148214821e8f949f0f8f82220d0d0ea12c0122850a0c3254a8a103808e020c48a1c5050a025c4083aa6c72e024a063a562a3a0e8a3a0e0252523a1c1c3a3a2287872c0121664c800810b9e12787813338c8d16190081074b004859c38015bf94d65254467d192008f9c102159d2c0122ebce1c0064e2b32737ca6b292a2332811f382042b3a58024102170404201083c19a0a6868a0268107082041d2f0192c562b2f80c0e2203888f677119dc10081e8ac0e771e8884623018212) (b 278 (p77Rp32 9 246 32 0x804100a05004060600ae8fa130e0204e0f040b058230080418c3063ba50f98ec2c0ed6 0x62485013c78a596052a508a54a90a1c1835814481222c2b90a148913a52a2024937965966cb2e8603a690e99e870b504901313eba380a4240c4c4df259248446df249640246cbfd9040c7824b2e00951a3468801aa86aa7a50a1d2634a0912a95081024e96797012529292903032f15150a2b01030303030703290a08080303111113438f15c0b38c9d4ed3b47d3b27417038170393b02c0b0fc5715c0e1214105d410386b0fc48538e2b029c53a9d4ea3c162e0102c5ca30287c562b010b8a20b4e9445c350fa52f2f80c96292994c4e2700954522a5588c6e211b885ee53138dc543e1f09c42051188d2e39840a711f1f4fa2d0b34d787d1f14c925324e84fa053494cd26924a246a351aa57e5c9c049450a4a44c1c0c0c9ca4a450a40514a4444444444444450) (p77Rp32 9 278 32 0x8db0d58ee17028120a070582201008281a220786c240e0702c140b040302a1f090040208 0x7d84d2501892210951e83f11c2308c3f058f414406248920a02d1e8110103f18c3e159496a4880284888e122c2851e111150050a041238209122071d996a4014244c5190628a952058a14145450a105451d2e024a2a3a76767610562a2a3a76763a0e10020e022210221010222210870a8a2288209c160b82c013f0c04f7e11827c13fc000f0480050c00013c004c013004805827c4c2cc4a0e227b201046ec018c4)))) (b 374 (b 342 (p77Rp32 9 310 32 0x1820180c01b1806030180c0202150a84801008040203070c06001048c0600104e814f28 0x7a3be3be3f2eae024a442852520e4a028a522a2a0e061414060622222687ffffc000000033f04000000cfc100000c0f0017e00000000067e0000000006385f80000000019f80000000018e17d81f884c00c08402001b005009204902480f403f023808c04605102880a002201607a001805002d03d004400803f03180f80acd4b7e00f921e345803e3db803e7849e1a58b161020e84db1018d82105b1643c13c2709c430cc062b88f360453604719c5904c1f0f0640f83e1c14) (p77Rp32 9 342 32 0x61be63b5a71c26251a8dc6e7324bdc49dacd72b75bae572b95fac20601dfa1864c921603 0x1fd2814a057a952a439956acf87224c50a142839932448963affc717814e2052f9f4fa7d41a0c9e33198648e05688804020100d46a3b0a257fe3814e2052f9f4fa7d0b82d06832b8ac56150b8d5a23b1008040200b82c16351a8b12dfe1380d2120344392524a4943183120e41c578570ae0dc3e9e91161302604c09818c158310621f43e83c5aaff2e024a02165252523a322a2a0e0c8a10141414143a3248220c3287fe5f2dc0716c9701ca729ca7010040ccb504c0740c2b0ac2b0ac2b06c4711c0453fa5e2e01458940229148a42e0811854020c2e828140a05028561d1403832110884d2acfe978b8051625008a452290b84c9e2b008300a0a05028140a2b81c2403018444e294bfa5e2e01458940229148a42e13278ac2a0106014140a050281457038480603088445297f4bc5c028b1280452291485c264f15854020c02828140a05028ae070900c0611088a52fe4b8af3b8029d84a008521485221852538560096a0501405014050ae1987c0c8320882209810a6bbff1d171702a2ce2053e9f4fa0100954aa052d96d4605029344020100804020168d50896ff09fd380d7a64240692524a4945387520e41c578570ae0dc068d90981302604c09818c5802b0620c43e87d1161a96fe978b8051625008a452290b804562b038040a0a05028140a0384832190884426084bfcb8092809b949494998cabab958380a28505050519958c8c8888898e21fe5c8c049404dca4a4a4cc30641c0514282828cc30300444990ff2e2a024a02165252523a322a2a0e028a141414143a3248220c103287f970125011f29292907192b2b0701450a0a0a0a0719191111130e43fcb8092808f949494838c95958388a28985050505038c8c88888721fe5c0494047ca4a4a41c0d3cac549d14a4282828295c1c0c0c4444910ff2e024a023e5252520e069e562a028a14141414ae0e06062222524887f97570125011f2929293319a72b01450a0a0a0a573319191111133a43fcbdf80af9280978a14948095808a2b9595808c928cafab83838c8c888889a1fcb00480172850a152a557ab2a54012560c18c18304081275f1dffe4a3e024a029652244a4a02022e021416965ebe124b3e4a0c0c0c0c1e202084d4d6bff2c88024009254a5d78b322c90c18cc019320d290322078f3b8f99702e71c99a6721605cb18862c617c4302310c218430860165bcb1a1b16e58c6b80b5a5e03258a4a6532f94c5223038400e102994c4e100815456070a83452101188c2097)) (b 406 (p77Rp32 9 374 32 0x5e419cdc64f305bc100782dbcce0735978c66331818f982bb82cbd0703a8d1401009eac3 0x9600901200ca1418ac7152a54880420ca8306306081084e97bf015f252f6b6b6b1915150a1d014715412b2b33cb330a0a150a191911112d425efc057c94be2626259d9ccc1c052d7c4444cfa4cccccc202044452d09afc17b001005e026802f026809a0268025016c07f01fc03f005c0040048012007c03a00c403f00fc025003c00f007c00f004801200b002c7232d480284841428507152a281a6002850a1420ef2ea602524a06525252660e0e060e2a422e2a2a1414222a84ba980949281949494998787838788839089888881818400018888a1dcc77b8ff1cb80929e9e9e8204129f9f8f83808404098404069e8f8f88840888a12e024a7a7a7a080c4a0e021010260c0c3e3e1a7a1e020c222286b9f2e024a5252522e2e0622060e26060682826667126640a866222284b0048f1e3c2c30b0c001890c18d9b32659121a9cc881074b80929494948b898083a0a09599c4999026158181888889a12eae024a525252262e4a220e0ebe262a2a0e14060614222284bab809294949489838ba280af8a8a838501818508888983a16c77f128044a050a0ac5229019445e51200040e4f168b45e57178582c13088452ff2ea64602524a02285252260e025602282aae0256265626ae56f22a2a2a220285ff19a811c01239f1f1f1595958a8aab8126a69f0590a6c78819108d0121bf7d4ff97012501022929292c05061113130a0a0a0d061111064332bd4af7f4267f3ec0d4fd090354f495254948710ce338c9f10c9f37c370344c1304c1308713c4310c7d0894bf9c4d605388151e7d3e9f42e0b41a0c9e332789cbe170288040201005c160b1a8392ffe4b5e2a02ae4a025e5252523a322a2a3e0e02141414143a3248220c106e87f4a052815ea54a90e655ab3e1c08a142850732648912658e) (b 438 (p77Rp32 9 406 32 0x783c3c091c874321c0e060221105044180c0502c42011509012010180e14ba630300e07 0x32016e02fc0014130554c4c6c8894888ab8040255408126b3521a6b2951bb2181a07895284c126a09989809c1402edb600033f04000000cfc100000cc13f97838050625349a4d2170b90440200081c482412090a8410901424542a04422134bf4804802805145ef54a0196675d705900b04000934820cfd201200a014500017bd52830275d70590da2cd04000920832d8f1e3) (p77Rp32 9 438 18 0x4326110ac3a1e0e84434077344e16145b0425e1a 0x154d410049791c064b2f8bc5ebb5daed7603018dc66141b8cc06140a0502814458dca68b198cc6e234bf0000fc4be4b240248d4302404ff005012bffa2099fc2dc00012fcb8092978a2e9494ae99ae8a2f898095af8199ae9998819898818888a12f1300a244a2f0a0a4529daecceba145c8053ab14195c6689198ac569d4e84422134a1284a9920478ab2acc0a812c200bbe14a0255866128662a8aa789e2088221e9e2a5ed19c5809292a5080890884a80a48094878892878788889ea1df851f2380c06032380c065f178bcb65b2d96c061f0f9ac2c030b8000000000dc6e1b2b8dc46004bd75184)))))
private def hot:DB:=p77PickHot 10 6 0 64 0x785a91cc6382508334921e8798acd032c801f53f210771c86e998cf17dd54591232a6e8fda1464851f8709ac7b1d92e185ca288951f06917a3e40263194621e1eb7324631c6b2386a77e412b48b721c9
private def rpDB:DB:=(b 584 (b 520 (b 488 (p77Rp32 8 456 32 0x162e7d6b1616171a18155019a14c16191716175c4719501a175a171717100f0f 0x1b2de16e690ee29f89b1d33de2299d57be963b2d0d800440e91d4351f8f1ee82dd0800440519d16c17e5b05488e0b8b3242c14c42d2e617be05d088b10048fb3a4c558b0a3ecebde0bb39d7b9192ebbe202275c323153542521dc666ea9fdcd453119762169dab0a133817db485b9410b77070faab9a8ce503134c2eb30009b60ac3a35c449d790aada73b7d4e92e840022699a6c283d905a3b2f9bb0cacf3966800456c390280f10511b80a2b06aa0cbc1) (p77Rp32 9 488 32 0xb3d55af10b92030cc74be1e21652385fcdc3dc8ceebe7fa697cde7f8699e16151857616 0x1f15415764f51cbf5f4af4c8f2bd025b2b30009a0e7e26b0040c88b5050302d81073860203a22c64420654f5473f14a2413cf2bd025faa759bd180f3940ca04b5b2ab0009a0e35015f8840cfd66205803a111620c1ca90385c9c00201a7d1c10311c0b885eabbaf4070ffff51df8840c6b07fbd7ce5033cfd4530afec831dd60e5164eff052fd0a05334ffd57e02a343583cfd467282030c14c29b9f571e069a76fd4dcd47d105fcce5031917240040c40cdfd534c15fd8efc5df47f9e9d8397e825b558004d0d4fab8f0fdc77e2103222c43f54de72818e70550559b44458850a05b54a08d6072400efc4206fd582952f097fa760db56609a1ac1428172c00efc4206fce0944588301549bace79048a825b3dafe3bf16d51a47508066513d3e518e42068f7416e5788307733e4c0eaa9227a7ca3caf3ce8e680a888b1030543fbc206fb4f0c6b95e9cdf8c50c8b8a02074459518207f9fa8a6f2e2040d4beb66513d3e5179d064afb275d26a1e31caf7d264cb3f1a9abb903361f1e3dd155800504f92103222c4051df504d8c62a69cf64f187340540819116202baf9ca067cebec755c78efcf3d3ae93ddc4a862e6a3d9808174222c427281866d24d33e5f8deac4136266fb33940c3c61cd0150206445880a4f63ef9e73511615f0fa2001040d3bd589525120a0618f6d7ef5fd9ca061e69dbc0ba1116ea6e6a2c8b9312a000818819b4934c6fdd34d2abf15917262308c54dac4119becbc18e680a92a9e081af47288b1014f6de6485f504d8c62a69cf64f39a002064458575f3bd58950c4a24140c675ac828dab2abf813330d8004103227a7f28e6f17719f4d347dfd104738392e5801c103222c40575f3940c5ff6d82)) (b 552 (p77Rp32 9 520 32 0x7bd204246128bcc594b1124322f0bef1075b2d0a461bd2285d25513405c3460509782e76 0xa8daa275c3141b300ee5a69887f13620840c90cff90f41636ed1030b0d4f358dd87ae744594a1e7fa26adec03a529f0dca3aa89712541c47772d35727988712140319ae76a49a649ed00e0439cc91b2b01b12b981e3ed2cc4874936e0062a169e49d20a4b7537b9265c3acabd395f8c51c91dabdf44d521a614c14c1a5fa0a05b2b5fc02a0294d07040c6941e63fe43d058db2afe12a9eb4c0b1030b0d6ec14c1a5fa0a05b2b50529a0e3583f666270f6a30d001032e772d3466c3b4867fc87a0b1b640c2da86ac05529e275ce1fd43950c861192d142e36766e0170b25a60a1d276434be9431830212a49253d70e383e9853074be3a82816cae560235818784a70a619b9724ea1f122f0818a5ca716275e842a2069ec60e809502121758082063c6149c1f8627e124e7e326ca7187800818a5a3f5c2a17ac72e49d43e245f2bf6621a5f61591148ee2c3c19791c8e381b6a6a49b70078c2a85a53d70c2a1543210309c2497529ac0b2aa1df109c93a87c48bd268e378373b423810a0793b21a5f5d7c2528630530a60ab1c25f30f4140b660601cb82686b02275c306cd850c30ba9e33c3e8ef82603d0ac82f4774ed822450c60b055897e51ac14140b0430558d12fca349f6828182aa4731cf0093c6cb018250e0cc1f24ea1f122f081b92458109cbb84736206c90bac0410341d012a0423c6071b541b0a926e42a2c8ca8f72f8917b84f305c98224ee510d2faa1f122f686b04084e5dc4151b28e020014a706b0361b3d9e797a8a60bcb03c02275c3147a3ceb014a3580e) (p77Rp32 9 552 32 0x148684a1a0a8582a150ab7a35676831c2f139ca6ded8c26ba32e860b1405e17874903017 0x12d9411204482c8b0aa321644870790a168a40aa6902eb48167a40ba5205fa3ae685eb1cb92750f8917ca70434bed88f6f096a746b854798d2c6c7ce07c074458845d376007fb5d75aa9e0c0819d1ae151a638a3129b1e6d0df25a943f9365f8717eb89286a9f825f74e60db2b304d0d60a0a04e58e39a02a040dd1e0c445885a25aa3bba35cc05469ab26cbf0e31101fa3ae60819d194b94e3a3c18b896a151a635d86639ac1c36529c290818a5ca7163a0c30af096a3ce8d70a8d2be62602853fb30e85eb1cb92750f891790d2fa10314b94e3a0c30af096a211bcf3a35c2a34bf92af1bea156bd10494fc040cf4e369838ba88b5025a6a029835e00f747832d12d561d1ae151a64aa7825f74ed95980041033a35c2985a25aa34a5fa148e29728f6661601b6840ce8d711148e38fa3c2431c6a30a406c8a8d2e43a4ec8697d580893a87c48bc723f5492531ac0f3fb30f094e14c2b22291c7194b94e3a0cb4f096a211942063d19d752996f5aa7c0125516f51532207c078ba6f511678314f8075ab954c8c6f3fb5a1be4b523129b614526b22725c2bbd68964a68db8c2dad73a98953a0cd75f722fbc1878c45d3b20102e84459e7f6f44cc9f8c126f689588b7aa94c4d6f1a0016e4afb283c16169e23129b60649fa96417480a69a0eb4f096a185494fc5900085cedf059979b73b26226d3d28a0b1b76395e79d1daa0521e7fd11698e22a8a74200144f18f665e691369fcaf3ce8ed502e88a6df628dcec986dd8445a639752a4654b8a74200144f1905a486151bb82))) (b 648 (b 616 (p77Rp32 9 584 32 0xb0503a1548870b29f990f93e97c79c8501c0b3e87c25218ec67503da242e182e8c47669 0x13f4015440160c0200f6d005317f66580874b5081a53cbf8109cb947021198330c2f926ce2fd011881c9d97a4ed2ae5fab7580b834352a7123b7151a4c0310912d99991b65a434bee2476adf834349f601cbdfd9964084525c8e96ae5c2069620010aa4e04248f9f081c9f976bc46f9cdb63c8bbcd29c5e2a4d6021d2d604228219250393bf24dac8108a0838bf5498096e3a5ac647e736d8f22f92869597c38bee4a927810a812d66a46d97b656ffb32c05c1a1a9523a5ae2476e1230b4486cd469300c40aa57495966b244b091f21c55295b021195f962001092bdd08529261692ae01bcf2d608d4a945259d3bc99dd2456708108a3048611dca194e224bb7e5547a644fa3ce346545a890e60a9272940129463e7209f29f5516c68ca9752a0010bf39b6c791779c5e20a4eb293e8a4b2a77933ba48c9710523243040e60a2bf2556040d0214896123e43cbf2f75eb91769c5e2b01408450449d3be5eebd41645d726d640845041c5fa0232179b20b616d0ac6b19ea3bc4220422919817c11aa3710905a99cbe8b2094e8d70b496b58082068108a086090d) (p77Rp32 9 616 32 0xb6034e1b28b1cf024a78fdf02320a0c4449344157e175e85dbf00108685a1a110483c14 0x252942fa84add5b68283ad7c8b44a103f8216cb25bf18e2e11c6223b969b225a391b6835866ba1000890aa17417323f8773fe9fa84add5b741d6be45a25081885b2c96fc638b85dcb4d912d1c8db4119adf686c77aaf403a1c6223cff44d6b20b9d8923f4d321ddd69ad50b9748074d544203112b1571bbba67f20a4d59a649376152c4002a07fb7499d89dc4245ea8080745124f14ae2101e30103123eed94b270e6b4ceea6faa4d2091ee89a3354a46407a5292986290a9fa02b33f91ba4cec4ee9044fbfd3b734539933646c85d0bb63e906bb6fe9beb33f91b8f317913b25882653cc0149ea8f744d19ab2653b884861b9620a7b8776c9647c8748c646b8dddd33f91b8a4d59a62277d24dd851f8acb1041dc6f201d14109137626a4da9a40560520a088c8121e3722ed5eb32dd103f8f9ce9c59a001481c6225647ba268cd5282104eb9cf14e64bb659a39d2f9ce9c59a001481c6225647ba268cd528210325b63c8168e719156af22672c8113646fcc941206d4d1653851f924fe73e1717197571ed7e448ff6ba4a47c879051cd8840c97e807438c44ad199d7572a3dd114e64cd19aa81f2f5059175ccb2840fe0838bf403a1c622568c49dc0c899e1ca66d859ecd59a6204a6cd10a3b9aa203b200a2140903b0802)) (b 680 (p77Rp32 9 648 32 0x3e1707a160aab84c220c070302984ab02c8f17b8520b24132164340d0a4421c0a0502ca5 0x2c2028dbaa8f45e44d4d6123e43d4b32bb51e8bc8991f21e88d4b227ad1fa7b4d6a48b8a8e175450b04a1d437537e9ec6a233e69b80a8345e8fd3b114d5198e95d370f3f914fc3dd4f429334e42d94e429de9b884826459341d60903f8f9ceac37518e2cd000a4253a27e2256a3e504209d745e9ad2177e1c5fa01d253a27e2256a2f1a99d219a240e93d314b46c82ea5f3f405667f237499a2fb13ba4102a96a176c758dd1f126367f237253f099e9580acea89d179bf2653bd27207304248d446931526b4d202b029147ca088c812513303a94a352719147ca204ca01d1214c345e6fc994ee22324a229efce59138e8bd1f1136664a090349491b9163ae76aab168f947d48c42038bf403a4a744fc44ad45e32d9163ae5a3e51ae921080e2fd00e929d13f112b5178ca41b228fcc9402c568e85acd1b90204c9d19401d0da2e14a2a16a2217a8885216e281bbba2935669dcec2287d2989854b100093) (p77Rp32 6 680 4 0xf17999 0x35ba9f546aad5317eaa616ab546a687ff53c2))))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 150 93 306 6 228=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zw zsec:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h27:(zb<=zi))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h31:((zl%2)=zf))(h34:(zH>=0))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h61:input30 zP zR zg zh zi zm ztheta)(h62:input31 zP zd zg zg1)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h66:(((ze+zo)+(2*zyy))>=0))(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h70:input27 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h72:input35 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h75:input37 zP zd zf zy zyy zzd)(h76:input38 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h81:input43 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h84:input46 zP zR zd zg zg1 zl zo zphi)(h86:input47 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h96:(((zR-zT)%64)=0))(h99:((zg1-(zg1%4))<=zsec))(h100:(((zg1-zzd)%2)=0))(h101:((((zg1-zzd)-((zg1-zzd)%4))+(2*zzd))<=zsec))(h102:(((((zphi-zT)-zzd)-(((zphi-zT)-zzd)%4))+(2*zzd))<=zsec))(h112:((((((((0+(2*za))+(2*zd))+((-2)*zz))+(2*zi))+(1*zR))+(1*zT))+(6*zsec))>=0))
 :0<=(((((((((0+((-21)*zs))+(9*za))+(28*zd))+((-9)*zz))+(23*zi))+((-1)*zb))+(24*zP))+(1*zR))+(19*zsec)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zR-zT)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=((zg-zyy)/2)
 let zd30:ℤ:=(zY/2)
 let zd31:ℤ:=(((zx+zU)+(zR-zT))/2)
 let zd32:ℤ:=(((zx+zY)+(zg-zyy))/2)
 let zd33:ℤ:=((zR-zT)/64)
 let zd34:ℤ:=(zg1/2)
 let zd35:ℤ:=(zzd/2)
 let zd36:ℤ:=(zg1/4)
 let zd37:ℤ:=((zg1-zzd)/2)
 let zd38:ℤ:=((zg1-zzd)/4)
 let zd39:ℤ:=(((zphi-zT)-zzd)/4)
 let zd40:ℤ:=((((-zs)-zT)-zzd)/4)
 let zd41:ℤ:=(((zphi-zT)-zzd)/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 8 0 204 atI).symm clauses derDB thDB hot rpDB 150 93 306 6 228 cK (b 37 (b 18 (b 9 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (b 8 (l zh) (l zo))))) (b 13 (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (l zk))) (b 15 (b 14 (l zd2) (l zl)) (b 16 (l zm3) (b 17 (l zf) (l zzd)))))) (b 27 (b 22 (b 20 (b 19 (l zd) (l zQ)) (b 21 (l zg1) (l zR))) (b 24 (b 23 (l zm4) (l zpi)) (b 25 (l zm5) (b 26 (l zm6) (l zT))))) (b 32 (b 29 (b 28 (l zs) (l zm7)) (b 30 (l zm8) (b 31 (l zb) (l zm9)))) (b 34 (b 33 (l zm10) (l zd11)) (b 35 (l zH) (b 36 (l zm12) (l zd13))))))) (b 56 (b 46 (b 41 (b 39 (b 38 (l zyy) (l zx)) (b 40 (l zY) (l zU))) (b 43 (b 42 (l zZ) (l zd14)) (b 44 (l zd15) (b 45 (l zexc) (l zP))))) (b 51 (b 48 (b 47 (l zd16) (l zm17)) (b 49 (l zd18) (b 50 (l zm19) (l zd20)))) (b 53 (b 52 (l zd21) (l zm22)) (b 54 (l zm23) (b 55 (l zm24) (l zphi)))))) (b 65 (b 60 (b 58 (b 57 (l zm25) (l zd26)) (b 59 (l zw) (l zd27))) (b 62 (b 61 (l zd28) (l zd29)) (b 63 (l zd30) (b 64 (l zd31) (l zd32))))) (b 70 (b 67 (b 66 (l zd33) (l zd34)) (b 68 (l zd35) (b 69 (l zd36) (l zsec)))) (b 72 (b 71 (l zd37) (l zd38)) (b 73 (l zd39) (b 74 (l zd40) (l zd41)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change zzd+((-1)*zg1+(2*zd37))<0\/(-1)*zzd+(zg1+((-2)*zd37))<0\/3+((-1)*zg1+(4*zd36))<0\/(-1)*zzd<0\/zzd<0\/0<=2+((-1)*zg1+(4*zd36))\/False
  clear * -
  omega
 ·exact row107 h89
 ·exact row128 h88
 ·exact row131 h87
 ·exact row159 h86
 ·exact row115 h84
 ·exact row123 h81
 ·exact row130 h80
 ·exact row116 h79
 ·exact row129 h78
 ·exact row132 zphi
 ·exact row127 h76
 ·exact row121 h75
 ·exact row111 h74
 ·exact row3 h73
 ·exact row109 h72
 ·exact row108 h71
 ·exact row112 h70
 ·exact row12 h69
 ·exact row14 h68
 ·exact row117 h67
 ·exact row16 za ze zi zm zo zyy
 ·exact row17 za ze zi zm
 ·exact row18 za ze zi zm
 ·exact row124 zg zg1
 ·exact row119 zh zi zm ztheta
 ·exact row4 h57
 ·exact row13 h53
 ·exact row11 h52
 ·exact row21 h51
 ·exact row23 h50
 ·exact row15 h49
 ·exact row125 h43
 ·exact row118 h41
 ·exact row8 za ze zi zm ztheta
 ·exact row110 h30
 ·exact row113 h30
 ·exact row19 h30
 ·exact row106 h30
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change (-1)*zg1<0\/0<=zm10\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row114 h25
 ·exact row20 h25
 ·exact row1 zT zf zpi zzd
 ·exact row22 zR zT zg1 zzd
 ·exact row7 za ze zh zi zm
 ·exact row6 za ze zh zi zm
 ·exact row10 zm ztheta
 ·exact row120 h21
 ·exact row9 h21
 ·exact row5 zm ztheta
 ·change 0<=(-1)+((-23)*zi+(9*zz+((-9)*za+((-28)*zd+((-1)*zR+(21*zs+(zb+((-24)*zP+((-19)*zsec)))))))))\/False
  clear*-bad
  omega
 ·change 0<=2*zi+((-2)*zz+(2*za+(2*zd+(zR+(zT+(6*zsec))))))\/False
  clear*-h112
  omega
 ·change 0<=(-2)*zzd+(zsec+((-4)*zd39))\/False
  clear*-h102
  omega
 ·exact row160 zT zphi zzd
 ·exact row161 h101
 ·exact row162 zg1 zzd
 ·change 0<=zzd+((-1)*zg1+(2*zd37))\/False
  clear*-h100
  omega
 ·exact row163 zg1 zzd
 ·exact row164 h99
 ·exact row165 zg1
 ·exact row155 h96
 ·exact row156 zR zT
 ·exact row151 h77
 ·exact row139 h77
 ·exact row137 zphi
 ·exact row26 za ze zi zm zo zyy
 ·exact row65 za ze zi zm
 ·exact row141 za ze zi zm
 ·exact row27 za ze zi zm
 ·exact row63 za ze zi zm
 ·exact row64 za ze zi
 ·exact row67 za ze zi
 ·exact row166 h66
 ·exact row103 h65
 ·exact row150 h63
 ·exact row167 h62
 ·exact row133 zg zg1
 ·exact row168 zg zg1
 ·exact row145 h61
 ·exact row144 zh zi zm ztheta
 ·exact row135 zh zi zm ztheta
 ·exact row169 zh zi zm ztheta
 ·exact row149 h59
 ·exact row138 h58
 ·exact row72 h47
 ·exact row87 h47
 ·exact row75 h46
 ·exact row59 h46
 ·exact row86 h45
 ·exact row71 h45
 ·exact row98 h44
 ·exact row147 h42
 ·exact row57 h40
 ·exact row58 za ze zi zm ztheta
 ·exact row31 za ze zi zm ztheta
 ·exact row50 h38
 ·exact row69 h37
 ·exact row94 h34
 ·exact row34 h31
 ·exact row170 zl
 ·exact row74 h29
 ·exact row84 h28
 ·exact row158 h27
 ·exact row83 h26
 ·exact row29 zT zf zpi zzd
 ·exact row82 zR zT zg1 zzd
 ·exact row60 zR zT zg1 zzd
 ·exact row48 h24
 ·exact row49 h23
 ·exact row30 h23
 ·exact row43 za ze zh zi zm
 ·exact row42 za ze zh zi zm
 ·exact row44 za ze zh zi zm
 ·exact row41 za ze zh zi zm
 ·exact row55 h22
 ·exact row53 zm ztheta
 ·exact row56 h20
 ·exact row52 h20
 ·exact row61 h19
 ·exact row81 h19
 ·exact row80 h18
 ·exact row148 h17
 ·exact row136 h16
 ·exact row79 h15
 ·exact row88 h14
 ·exact row33 h13
 ·exact row97 h12
 ·exact row96 zm
 ·exact row38 zm
 ·exact row40 h11
 ·exact row95 h10
 ·exact row54 h9
 ·exact row45 h9
 ·exact row78 h8
 ·exact row47 h8
 ·exact row77 h7
 ·exact row93 h6
 ·exact row92 h4
 ·exact row90 za
 ·exact row51 h3
 ·exact row91 h2
 ·exact row68 h1
 ·exact row70 h0
end AgB
namespace AgG
private def atI :ℕ:=_hT
private def atoms:At:=p77Pick p77GAt 11 8 0 217 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 8 0 217 atI
private def clauses:DB:=(b 120 (b 107 (b 100 (b 97 (b 95 (p77PickU 9 7 0 95 0x3c2c962b55b0882c803faace0713a05cf66c0197452560f1382251291dcec7c4a2a41a25150b46075000c4164d2daa84c2e178e0940107040965804828180f0904c30971b969580503864380403130ae6d392615eba01068361d1b11892542c970e6b75caf14ea85c2ed7a) (b 96 (l 0x4f93c02) (l 0x348d002))) (b 98 (l 0x4b12a02) (b 99 (l 0x5815c02) (l 0x2f8bc02)))) (b 103 (b 101 (l 0x4e13602) (b 102 (l 0x1605602) (l 0x4d13202))) (b 105 (b 104 (l 0x8a2080303) (l 0x842080303)) (b 106 (l 0x5094002) (l 0x328c802))))) (b 113 (b 110 (b 108 (l 0x1e07302) (b 109 (l 0x1d07202) (l 0x1404e02))) (b 111 (l 0x1986402) (b 112 (l 0x5715a02) (l 0x1003e02)))) (b 116 (b 114 (l 0x1ec7d02) (b 115 (l 0x3d0f202) (l 0x1083e02))) (b 118 (b 117 (l 0x2809e02) (l 0x882080303)) (b 119 (l 0x3f0fa02) (l 0x3587a02)))))) (b 133 (b 126 (b 123 (b 121 (l 0x4491002) (b 122 (l 0x4691802) (l 0x2007b02))) (b 124 (l 0x862080303) (b 125 (l 0x2a87202) (l 0x308c002)))) (b 129 (b 127 (l 0x1cc7502) (b 128 (l 0x338cc02) (l 0x1a86802))) (b 131 (b 130 (l 0x4791c02) (l 0x4992402)) (b 132 (l 0x2987202) (l 0x4110202))))) (b 140 (b 136 (b 134 (l 0x4181002) (b 135 (l 0x5314a02) (l 0x378dc02))) (b 138 (b 137 (l 0x4290802) (l 0x318c402)) (b 139 (l 0xa82802) (l 0x1204602)))) (b 143 (b 141 (l 0x5a16602) (b 142 (l 0x4892002) (l 0x4591402))) (b 145 (b 144 (l 0x1d87202) (l 0x4390c02)) (b 146 (l 0x1f07a02) (l 0x1f87a02)))))))
private def derDB :DB:=let p:=p77Cl32 9 511;(b 435 (b 275 (b 211 (b 179 (p 147 32 0x9cccbfa873e7ab8ce68a630212d82c62382aae287381ff23982088f51062883ba55f139d11f86fc4a40605ef0cc692b7e1c28fb0e1b8744621ba691ccc380f88bc3733d8c5bf115c1859cf868165e191c866fe220212ce2613622c02d3cc3216e13c5fe2a8338886a1c376e37e2202e510f0d1e4073e1c05486a1baa6786405c2680e003d930c4d85c23240c2233ac227f470506cee119c5b846) (p 179 32 0x604f4d788eb749978889008057b1205c578660c2b5e4088e8d4a013512023c002c396f0df586aab84f8681531986e9c40310e16083261c007af6188843621bb041f1c3805c979e1a1d4cd9e34f511cfada96819000c28c84a0478125c1c911437cb1fa1bf24b02db35f0d02c0cd4c392c3fe199c991e1a2e9ef61a01bce38380aff0c8bdf8893f78a7e89472329410cca925fc233ba512dcd523be43fa5e4ff84e34ceb168467a88bf0f069f128645f8c6e98f3f7884631846aa867b96e6bfa621888853a051384a34cc713a463295e5146ff19803d8e7e5d872524d8709469697ab18c611bca)) (b 243 (p 211 32 0x24007089074586c4a67fef5158418e33121e2c15d673e220214e0260b622c0213b0d115832ca220b6a2c02e73a721c857745ad40f115c48f81012ffc05e2837e98a0cc90b3d02a9473e1bf13927f9e829c002d144ea0ca90e1ac13ea1ff51581d25400b96e5abb21c110e6991e22b951d42ef229a486808117c586c038f988ebc9a83111d77c2f02239830af931563f8ec0e06bc4088e794e7b311c5abc311f8aa0bbb9d8188e6be49847c55141a183918d458067914d43806590cd4044808d174fc455f71b8188e6a7e7cf884526986b94c) (p 243 32 0x783f40179374d3a8a308669027c26820d257fd120e0476d90c44116042a91bb8903820c180100429f464d070c2e3f88fe502024026650c4b941415e0c285a26c7813a0d580c414e7040fc3bc9a792fb15f02ce590ff6ed44c30aec2838a2c3990a2478b47a4e70444c46fea647f9267a03ce4d4176124fd211a5f93ec26286abcb0f34f8a8082c6ac8709199a8f00bc963a233063386acea16fb14c1415e6d2f73d706f2ca3045075af90ba150531b4324e60466e2204470c919ae8f8820c200b4bd898b00a33e5c303f108ca17ed25f65e311f01780a98ae18af8a3a21031066e161c57075143f491c660d86cfbc2b7f8ca35f8bab8fff5484069ae11030bcaef333f8c8186467f797bee3b02639a7f12ad7e329864f0cc194a03b3b8a6))) (b 339 (b 307 (p 275 32 0x511818380aa92e991008148a83b8b818a8f00a1fb2afe40f7843906097818380bde1080f1388fe518467f40fd2b8ac23284a2b06a9795650559f054abb937e0844210e4e5344678fff7d582090c2fa20a1454147705bccb2000c6489e41c43984145518113fa989f3c2a94e3e27fa4b39012628fbe8c7c4051ebdc26a0a0c01678c42310122157ea7a820078700c0083b24383e60ee23e240202020736ea4e363c2668f342feb8ffc46fe24a024b417015e5ad79264830e07dcf620668125c18e054a511c1800c2831e2788f64002a7020d89ee09b89efda7e2a03f369d520404e1dc18702040bc9271a03835f77111f160199e005e115e09c2b94408669fc349fe8ca7836965302909009dc4b925418ffc89b90e3e5cca40535e47d039827417857530812413dfef11c8a483294c09b89efda7e2a038c481f61cb420a80814e08a7e1794e3abc231fe4a9a8463f08d353dc6400ca30baa) (p 307 32 0x69fa07e0b9db25d645e59e6c88996bcb423ebd063af3a7a9c8b8a50fc7091855155b028010056dd458d1378d61897ecffe64a030c08ca16ba46023c02fe16134002b8502692e9ac0810bef888e08271fe98107f940ae48e28609ac2a04ff28ffe358521197121f7f6227fceb4d412eb288e16e1be52e07fcb30696b82e89b8df9eb837966186161cabe095816a4382a332df18f1481489f5731625f90be6edc66a820b7e90294570453ccff8f5821cb42053020821fa5dffde8c5db299b0c705220fe15a8864da3f7b9cc382087d3e38d89d7f3d76cc60c31c1d1f9b924b7f97396c0810ba6ea302338288f01352f79bbf92ca40567f802ce1a6720431e5a8ce1e84232efc62504610d42312fcb9f82ea58c6ff1af65237d664f47ff0818341470b50ff88cfc23e6365df314234542ef9cb9b081cc20a08a2862bb00508a4d669c54fc16451566042bc908d293e69223e40fe03b8c7914708758c1421ecff443051b7d24de2fec73050bf81f0218312043027e8f2538c4bf18523df97252291a08d332897e92b6a)) (b 371 (p 339 32 0x5df49ff8000a183592a98c0ac78207a27e584f92f926085792c0fca57d641e6de598a45c6b8017846b857288158f040f44fcb09f25f24c17ec4698855fd85050a10e000e1daca97846d286b88f25e93ff1094d028e671bfd37194652b0a0c70735c11e5a5d205288d970c4381518bccb0ef35e20858101005305f15160411c30863c72007e13c5216040a0b0c4281041658733fcabf2bc23a92471bfc25401715a4a7ee2862c668658461f683191e068c2086ab026ffcf30a4434c51436d8f8d0c19d1624a308cff361020206f91afc7ff3d52a705550426dfccc215fceb6bc73f08d350bc395a8a6946123fc6bf884e1c8504dfc84c48a09a8784e025e6c0a4c008603062459ce09f48801450a0ee07c08a28463a8b03b82683cdaa1600a1962aa78ea821d64005ae2b2ccbde31feca71dda1ec9075a46f2c07df4f5eb65545fc7fc9dc144f342fd8579860a2fdb4abd15b83f912f28c145fc629fc5275b5e76f4251a493f08d351c02efe1d219648647fd52a60e705b0474d3614306152ff0de73fc90432981014b5353ad16010edc0830afc1a9220c58f1795397068b93935fd75f16c240097e3a96a0ad3dfacce52d61b108fe58a4371a4a1873d8def651f1539b21a7d9a80d83ff2d4a71ade90947e1ff8b7e128d2ec05211946508dd554f9087fe538eed1adf55bc29794828f84a34d453f7baa) (b 403 (p 371 32 0x641c7ff084633f84b714869b944bf23fe800b575056f08469ff946388f2d22fc34822a0accbf0f5ef10a3e17a6852f86845a2a19ac7e25e2182c13cba9be40e38579460f218a1b425a7854032803009802cf88aab1e7c187022c185ce088070a14aa0e48393222221f141f883fdc3be824f2af989ca4809464df842312fc292efe237702716fca59a8a08a5aa3f1110c9d4554126b7ce60451790c5d4124cff8e1974838b283023386a6af92fe68a42728bfed5950504364320ff4b638854e0a20be38a5a2c1ee050688728002850214116423c2a0e0ac3d1d5a31d483fd94f128cfe12f453f1ad6528f7f444d1ff225f207313313f8847de45640450c13dfec9ec975183c61b6730624800510b6f386a62827c08107e431a1f953950a6383d187fe71c865f58fa54bcaf8a80720171cbc652b8a58ee12dfc291bfeb938d645f887e11a5251d63f790150fffa754263c9aa282b8655fc1262002605b403dc16f2c12c55581807eaab7c820467f092fe1489ff34f5e74e0445f84214a6a3a9fd7f86408041fe4bbeeaa420752bcaf788609a71fc210b7531450eb443502c63458114fc2f29c71a888bee4a9795e23f84a13c52d19523296053e0f21920bbeb6480a0e0866820240961d2bb0390b42f29c6b5b43d78849f2bec7a04a34d56378ca35c2a) (p 403 32 0x1d0a4a308dfe45fc5211d4a139ca921fc7882ea9d64f7c00af2d6bca304540fe0ae1c840852e0864bb89ec79af06c2852a5c8a316e804135c108b42bf062c00036f4ccd0e6c88b41c114fbf860ae1f5f764b02333ff60024a5c113ec347c6928468a8758316809e10cbb2286d9b7f94f6047a451ffe1f2182b865dca021c60839820aac287560479906182422c3c0ad28002df45c39146fa528e7c6be24a029dfc840c0421bd845f08d37484614d4615d4f4c1741c4506d3c2e961c80c8bf826a2086ab4a7a87f1ffe08e09209f6a608729cc0946147fd6335fc710953b3541881e413ed0bf1df6599f912f38d352fe785d1a092090ff04f065358d15fca30a3feb19aff51b550354f0bf9b8a37c489444be2e80e2631f1b0ef9db0828b9976a418858474608800a193bf8854d83e320d09f9c3c044be52027c60869926860eea821000be2a2c08afd4c4f5f164823f3c0e78a9c93fd240447eedf5b07f93fc6ce6cb404a88089ffe3c080816d58b2dc1c050c145ffd9f9aa0a21aa6b066d58b9e0479b1dc119c28bfa43fff133e11853b354320be6be72243e35eca304d427e21a18678241fed0439f739816842338463f3b42223476d147b4852512fc201a7c3775415b42d0bca71bce2dfbc424f95f63e82338a821f84a35bca))))) (b 563 (b 499 (b 467 (p 435 32 0x7200aaa8a43c70e02538208b350dfa13cbae53060b4fb262382041a089a4a0e0243836eff505d8328ec094235faa7e45d0c038d33185a1b8c65554c794fef18d65dfa849f48467dd52318d2aa97b19c273fec233e4ebf1e467286a7f5fe190251ffd8268c7ed18feaf3917e3484a51866a29638318229e69fd325d3e91439c144f0d362623c90ff2227c223f8453f1a4234ace11d47b5941b41cd30cb35d2c11455c510b1faafa4c2948b7c4f7ef6262a17f533ff89ca480da88c7cd4c97e3df0dfd9cfc4e4f404316304f14914dc693db3c7343b6d0c31566069820866dfc12613cfa7316f15060450415455caffa6d82f870e218328628aa3023b8f655f8457f2a5e52083e5294a978ef118c236d430c0821a9c025a229530e78a2cf31c0aac1973fe303834cf144b0306104000314305460413958039b519c105b279243341041c49bfe609cc1bf086198f761d091b214b70430c5773327e701d4c50609ac29a11918378e1a64b060ca025b8328ec09d13f5c2c969dab28084434332f42169585145bcadfd342fc730497c11c34436e71410c534f04b4453d01319c30c515c60a7e138e2328fe0078477095a24154a19f3519425194b02942fe619f57312f8843c1443fa62a2a1ff15539d1390afd98e9b9989d08) (p 467 32 0x39a62043b620c770427238d42af0a3bd20a5ef607fa11bc91c6294e4144fc075d7a90ad4a92e0ca01b305ae0f80819100e815671818cd0d1fa04188ecec00fd8201c090c1c6a01d795424c77050be2efb2c3190ffa181d15a881076e54a72ee1105c09b00c0c780c51ffa6e3f719019df90f7e1c54045408d78578e6082a838808e0a5284ce22b0268fa33f216fe29bcca4a82d01470623822a435e15e318b47e81062387fadc1c20240256215c49e28ec8a100007bf3b1a01f5a10837a0ce0c0e881d2f467451057028e808d0a7ae01feacf8c68602697b070b1a0114fc2f29c625f880929708996e51933f40bd63485b5486929483f28fc44ba6f509ca1d00091452bfe08665028216cba0c)) (b 531 (p 499 32 0x187f5d44ef1500a13332624085b53432620196681948fbf6857bf090950ffc233144697de67fbe2118de52d4d5307e97f50c1ffc4bf4bc66a8321f8d0354f0c8e9c6852dc4aa29bff8514002c2060b065550c94981f500b92f90bc0c960ca4c0474a81563b832420e9e14285121d39b2ddf00fd08181a600d4c94e1f24218eebc08ee09fea041a7f04a90364a6142869a551bffdc1259a023fa782330a48408d02383fb1c1402e4faa68884a57f90a0c40e0ec3a166f890e041ae0bb85050521d3227d13f69ea308d1ff29417f7e08618638fdc21aa5b09bec3d740c3c14780a5ce4cdc2dc15cb24c11e07b54502828ee3c21c23d1acdffea194c1887f109fa6e5f1321147e81062382ae65cfa3efa8e8) (p 531 32 0x2bab0a953c0843b92169835c21c8d7e018902dc7828320fd03009e10e707eb48efc864b0635702ac50a8016c4818e3a68a2f89015c68ba7e1aa4874117c48013274310f0fb9e1b86173c2642b02c0186cdc44cf19c1ae0bb8505051dc21f88fe188d7bb3a65dbc634897e709469696b19b6a3bc550f0c2ca82906ca7072c853904710cfbd870d00b933f06436b8449b165419fc62ca703e6b48700d53413cf08a1fe3d8768a19658608a38aab2360c8a09e393d0c79a88b0c678a4d25862085aac0e8e2c921c8674f05c30e27100823ce890108596e0a39e138a2862ba888e17ff0c80bb5610cf6041145551444e403cf0533e30432538432451586008dd385340b0))) (b 627 (b 595 (p 563 32 0x910ff2dc977e54bca4e442b15047f28ca11aea2830b904e0d233822c8d0741c5833f5c974f05c1830601882a3845e850aa110a0344f90534887ddd8a3e2af3119abd4436ac18452413ed77d86d88c3d92d068c36ca083807b8b0a884cf19d30e0221c0a0af4200b662c022360c38294105038a9de08774848c4062b218e08e21c795ff0435d878e0e7c0e12942765714d5d0645ae0320c60805027a0ff9c73806cbff9ac0d506b6d2a9e3383a80c1616c45a7f8d3247d5da8a7f95a0a5ed43a51c315c18a0c4b101649012a2e196e2a10a8459b120c7a1d4304cf35c7c8465a94e3da46908ca5aec23290be038d2e344311be252841850085cf0504102c8d0) (p 595 32 0xad8322e0895e07000532fe78900b1180868866b10d34e1882c6c7a0dc304fdc140666954330601a04dd432450435981810320b02c223c33f09c1432a8afcbd73a140402dd354e4597129c3dd4508a7050ad8eb0838c47c0c19050540e188717dc2317294107019d52341ab870c028322cb76f660828050d2164e882bc4a99c80a08b008d8087d7a18b009cb0bf9f89008f3a560972c39f90e0ea0305c0c1904b3c740024b63e043ec1e573d871f2578624c7a5e93ff1094d61cc7ff4dc69295351c471a203622a710e2fa05c173041fe57e39822ec48062c19d0222714e)) (b 659 (p 627 32 0x3f4e01005a1e87705abc82817ab0bdaf7a44c0f4b148475aa34110fe0c18ca3295f5248e282d29ec58051a84238149134941c0477570191c93d42807b94cc1b8200b0f910f30cf381d3d5a3104130039b7b120b069232f280328ee48d5933870ab640a1e60c027e4e3e024b563403a40c03e40c02fc192227c04e653c97060a0c8257828520f90303ab89130715488d028a5ca0f258590228a193bfa0e61782014be58b01ed30a018782d1f88a29609fd8270cbd0b2edf2a085a0c0a3164782e4226790e05080f0d7bf8cc0a3169e18374a2c90e) (b 691 (p 659 32 0xd12e0e44109e341091b167d0ae79bf848f60b82b2704e29d99cc4cf15c08e193b7089b3454d259ad0f5270500cf05d9802a1c681947e402666ac18074c1806b80c835b06430ac80a0020464ebf4911dc3453c273cca93e18a60b0e3e623a040c86710fc23ae466210bf608d2116fc13014bff55450c4082907d82e1a443fc94e35ada125fca97971a08d350f465194617555d0641511b4b0c81aec2b7b11c1d306017e9cf87a1e8670508b523d3d04026792e) (p 691 20 0x8e061a60c2780ca7e0cb402e9503296832f60b8ae8a5967f2096bf50128027334b419c0f614033c17065c1dec381e7a3828131708cfbd8b007cb4294fc1906360c8222232e669e2c292413c52d143ff98c01399a59ec))))))
private def mkDB:DB:=b 147 (p77MapMask clauses) derDB
private def thDB:DB:=(b 339 (b 243 (b 179 (p77Rp32 7 147 32 0xb068d1a3804481022808c0e0450a024450f022408102040810204081 0xcde3ddcddfc00000dcccc8fc00f13f003c4fc03c13fc03c110230456142705c13860982700440800) (b 211 (p77Rp32 9 179 32 0x6020100c060281209008041401008040201118401e0704804020904804642019cf970b7 0x30130b13c13c130481408c101d10c04412080a04142811028136fbe48008206ffc01104f1b636d9b6d8dd8bc162f179dcee773b9a02613098248f0783a0c766b35acc8e0b0d068341a0d0d4764d1aa848e958e38eba61a658e386b984183800000005e618e786186670c71c71c73a71c70d31c33c30820820832c31c71c32cc) (p77Rp32 7 211 32 0x164058d121cb10030afa61c5c601022060c2e30613184c50c180461a 0x20161824029c160a167f9899988e496df1c00012d11bc6318ce319c6f17c00000656170c2200d101403504cc430b0130121ef8278260270f04f04e1e09826027823c13f01104))) (b 275 (p77Rp32 8 243 32 0x837749f5c48fc46bef8a8532353238131313110c080a080a0a1e1212010a0101 0x99d9bb888889998b9c9b0000388888a9133b37704663331933000004421152243b612442c8009000d5c3c0d1d1dac9d3d3e4d3d3d3e8e1c3c7c606084e8875c850c84300c0dd90e4041c8c8c6868d4d62cd4d4d6b524bcec04d4043c3c3ebd0f122c5973e7cf84083d7c52206781000001d10802049845501b992beafabe57abf9f9b7df433d2c32a12930020091861969d04cb49a4b3329c1e3b4982c1e0f03b4c4ea34180804020101cff273f80c0ea3519fc04962147ab162c58206c40af4e7eba25ebd29d9820955c1e10799554152ebd2d95953908049948aa4a1a0154c9492250d00954c944a434024491532812354a84ca50952a129109005898262609e17e780109f8027e008f08) (b 307 (p77Rp32 9 275 32 0x44a25348e37ab646c964274d667552419d4074446252e92be9088b51a28cca15ca6d40b0 0x84633dce708d253846148d0000001084e542319ee7384692a4630a46800000084272a84633dce708ca118c2748c800000108421094a8c67b9ce518c3348ca0000c52908b484252a27666f2f2082564444856a880044c31c73ef3cf2df7df7c31c838e39720b2cb5c30f33270989c4e77b79fcfeb777bbdde0b3193d10ef278bc0810080842007038341a2f0984d06970c71cdacf3cb2c54c96db6d33db3c00000030450410430c6330c71cfbcf3cb9e74cf2cb3cb0cf4c71041042c34c30c32d832319ee7395ef385e918000004a338463084254151391120741311111021201000222766640ec22666042802a0044638e7de79e586f8e99030c31e40658e9863ae18659902319ee73942f48c200004109461198210158e39f79e78882408208e38e386d8e91041040830030c18658c64b80c0e07078bc1e0f1988c96271389c0e070381c06670387a5e080402010331f84c7e3f0180c16961c389063c78c14402850a1c1875e183060c1804f0e4c80c180c18b00770f0f21231f1f20001a1919190f0f070f19270d0d0d0d0d16bb24271a202e07071743c7c7c9c3cfcfcccad0c5c5c5c7c7c3d0c7c32fc28282828280fec382ccccc3c3cbd0870181c0e0f1783c1e330d90c4e271381c0e033b81c410f030180c06198fc263f1f80c060b4a1c06070383c5e0f078cc36431389c4e07019dc0e20878180c06030cc7e131f8fc060305a562e2e5f1e5e5e464e4e4e4e2e178e4e2e641414142a14466226628e16164684633dce72906148d40000c52a48b084a5408c67b9ce5186691800000405210c1080a8618eb8e38a18299218a00051620a289088082299bc2319ee7384619a47f0000100401004655200846908421024818842019530430c75c71c30c14c90e700000100304104500cb8638e7de79e38e38e1ce3de30c30c3869a618618658c6584633dce7084631856919c000006f08421288ab08c67b9ce108c631856919c000006f08421288ac71cfbcf3c134d1c70e71d31861860492491430cb18c) (p77Rp32 9 307 32 0x4d2f2049b5eb12371b513dd847b361dd54a444ba54ec24eb6d2617424503033472391289 0x7084633dce7314a51842508c6520842115250958638e7de79e10e38e19e78e19e38678c30c30c1a69863996162e2e5f1e5e5e3446165e3e1e3e1e2e2e2e162e3434343434167676164616858c2319ee738c6318c615a461b800000c21388ae18638e7de79e19658e18618618e98e41e10410418619e678638e7de79e18e38e38618619e98e3be10410418618619467c2c5c5cbe3cbcbc7c7c1c5c1c5c5c2c7c5c3c68686868682c2dac38ecfc2c2c2c8c290b858b8b97c797979191838d83818b8b858b8b8d0d0d0d0d0585b5871d9d85858591812108c67b9ce3295e70842103ce318c63084e84842550a142850a5e3972e148910e243831614285042c58b162c5850a14d1d0a14e821452e32cb08820310304508208214514514514238e0823227666444200002202222206088020476660444200022022222088022444eccc088840000440444441100448c31c73ef3cf18b0cf3c31c33c61861860d34c30cf330c71cfbcf3c62cf0cf0c74c33c61861860c30cf32118cf739c2739c2918cc00000108421495458b3a169972e20e9d1e34787162c58b3a2c10b0408102042c8850a44e8c67b9ce739de7185233800000021180e1484256158e39f79e7a69a698e386386f8c30c30c3b6026eaa1863b464633dce71252139c6148c600000018c69084a62a8b165e3972e20e9d1a3c7871614e8b042c102040810b164428522742319ee73892948c2919d030000000c650b4aedc63f08c6119ce918523190630008320cb309578584898987878d9f8383828495959487838487858043859385050505028a8a8080a17c7a6fd79d6daf8f4de118cf739d294b46148ce31bc00000650a0a84633dce74a5230a46718de000003285a82a118cf739d2948c2919d0f0000018ca169508c67b9ce3495230a46141c000002109ca)))) (b 435 (b 371 (p77Rp32 9 339 32 0xcd05a7294582a4f8e2612f18477552d57eef7bb3624686eaf4ced1532c91ef07d9ad6077 0x9f14f00f0570570470472df84f28f28f14435f13d13d0ab74719302b0ab40335707f09e09e09e09e09e17b1441e303f03f35f631eb3fa60182a0a8220896fbe419060b68fe1e580148004eb46f80f902408b66e8b66196e2d81e07a3ea6118cf739c8bb8c290dc000008329489085e5608618eb8e3885ae086092b8000051620a2c22020a26430c7bdf7c42974430490d7bc61842c414910104a328c635ddaf1bcbb08d1f7b442114a82b8f1e7f5ab56ddb9b1e1e7a71e5d117d62c3060c18b93364c9870e2cec71cfbcf3c73c71c70e71c70cf0c618618f4d30c30c30c0331c71eb6db0c71c71c35d31c515b2c41042440c53c30c4321452e32cb0071c70c21810c20800cf2450c104104008220c899d9bb88bb998f9c98b80003889118e18e39f79e79659638e38e19e38f0041041061b66430c75c71c52492615cb0c30490c000000540c041156328b165e3972e44b85260c1810a7458e04081020a1428522760c3871ebc78f163c78f5e9d3a7064e3d25e40810200c5a74e8c387060cee3c79fbe7cf830e4c1972e3c7871e1c1a32c3c40810201870e1c1830e1cb9dc38f1e7ef9f3e0c99f167c787068c19e1e10204080c3870e6cef0f1f1f3fbf3f3f333333172b0b0f172b0f0747071e0f1414141403030f0f0f0f37431113b332117644007016165022e1428b2f1cb97224408f02014a916a428b16397823a75782041489d4208514b8cb2c220804604051450214509708b38e5c220c89d9981110b33008a00b8380913c1830ebdfaf1e3c61f1e3dfcb064c3c80c1830606ee58f072cef1c31cfbcf3c41cf1cf0d31c70c00000000cb0c333c30c77ef3cf1073c77c30c35c71c04000000cb4c30ccc2118cf739c452a4e148c200000008421395c0c7061c38f5e3c7821224fa74e9c1933e54810204082346546a3060d89d1c1870e3d78f1e0c60b163d3a74e0c98f064081020401a70e4d183060c1c33a02276662244ccc02e88e220224618e39f79e78e71658638c30c30c1a698638e18638e640044eccc0444c4440d04000000408) (b 403 (p77Rp32 9 371 32 0x81a5134db6da253c147c2fcce8b45a48e00343268ea8e130497b790a098341a083051ce9 0x3e86261e1edf0eaeae1e9e9e9e9fde7e2e7e3e27460ed8ee383838381e4e063e86308c6bf9ce15ad6b284e10a5073884210425738ce73fdef3bdef79ce339cee318c63ce67195458b2f1cb9716244830a0d39f2a2c2a73a2c61f040810216042853a8b165e3972e2c58b061c181465c88b0a8ce8b105c10204085850a74633dce71ceed1866918ae000020184212b08c67800050846108268294c5198a529565090a9279fd0850002424b49cccccc028282998505a6c58281d70585858c0b458680fd50e5000912b750e1cc16ad5a2850a1508a2db028399600e19d13911244411041511000230423cc6738ce709ce399c84390e42102920d45798ce719def09c7339c84204212102448ca984635bce710c3348c030000008063084252b308c6b79ce320c3348c0000c202bf08c6739c4b9986308d2304c0000061095c2319ce712e650a46198000008211802008425713377707b11932b00023211911122319ce710ce318469182600000100c61084ad78efa755f25d3a086197196596206182da239618210410e39638e51e08267f80f33f23ca794f43e314628c501e15c2b80f0ae13c159c34e6315f787f0c0180688700e087c380e10e003c079ef5af1fff5e379cb3fde72cff5ecb3fcb3f8618eb8e38a5965961860d648658001651429429e50208a6401096a9488f30006555462108a220900015c3870e1cfdf3e7c18a264d78f2e0d7a31e3c20408102130e1c1830e1ce) (p77Rp32 9 403 32 0x611ccda8b63af546e24f19d94c453859fea861316246c5121d78a85bafd10dc542a9ee99 0x638e7de79e79e182fa218e30678e30c30c18618e38a1865990113b3313311110581331000002228089d998888884b08d8800001110103b33223301020073110100000020002210a29719659041008202e70a284b9c29c104104104584104670c30c30cfbcf3c22c33cf3c71c30c34c73c70820820833308c67b9ce219529490e618c291a847000000042570e1c3874e1f79f3e4da478e8f78347bc4081020417464c9870e5c39d04633dce721c6338c6148ce00000009081088c5412db01b249061e0000f000406f0c30c30cfbcf3c72cb0c30df4c70c20df0820821c30c30cb33c30c30c33ef3cf0c32cb0c30cf4c70820821df0c30c32c632e1821865be38e082bce38820828008e38a08248067c62ffe1c78f3f7cf9f2e5cb97161c18f460c19b044010408102040e1c9870e0c3873b08c67b9ce5294a208d20218030000000021184212b1c31c73ef3cf2cb0df1871861c61861860db4d30c71c30ccf8618e39f79e79659e182f9031030c30c31ed861a2882186658105858eac8e8e8303209d85a0810ea3c489830983159e81099414252514030308a1d99801118331188099a2180001118cf739d2938ca7188e918c237846421021084a544eccccd809841d4040c409055504400888514b8cb2c82073c52cb1425ce1400c30c32032030c208cc2319ee7394a75942f48820104000000118421084ae18e39f79e79659e18e1be38030030c30c3063a6986199f0c70c71cfbcf3cb2c70df2062061861860cf6d34c30c33310113b3322000007010111111744000023c70c71cfbcf3cb2c30c17c00c60031861861876c10534c10c30c333184633dce718c6118569004070800000061084222ac6118cf739c6308c334882011c200000018c21084ae3c79fbe7cf8f2a14285045d78f0f6d38f06400033e40183060c190201c39d00210851729403afd80a98370842308802108a))) (b 467 (p77Rp32 9 435 32 0xc8742a153e2096cd67bbb8172236380140420a444f1259c6e36e28dc31f8f564a3d476a 0x1550204ab80102551312aa189618658e5861061041041271ac186799618659e3843841041045c671658e396647830e3cb870e6c3a3068c9810f5c180000001b0004e1d7121c3a38f1c9870a2678b13ad4a926edd848024993063c7f3167630384c46231188d2b2b95904232b09eccea75253f5fafd25128b41309f712c6070991c8e9595cac822308cac27b33a9d494fd7ebf4944a2d04c27dc4bfffc8613079bd0e572b84ca61b379bc9e172787c26a335c28ee0804020102f098bc3e1f5fa589b0019988888439c0a08999e11b4c7e0335b90180c0e80c2a1501854260a69a72b81f3007406037025abdc498c12491412401a3003c41122f811122462958c6be9a060c89d469cc8fe46b83c06472398c9e130993d0ea331c3c1e1008040201021a4c86434380c06034f84129831e3c7cb56acf9f3e7c323068c28c18325871eac79d5c1e032391dafdf178bcef8fc7e3c3ea33307c1e100804020930d9adae031380c069f4ab83c064723b5fbe2f17a4cdf8fc7e3c3ea34107c1e1008040209335b5c06270180d3e97061c3977e3c78f3e4c993860098f66fc780000058b0e3c183060c09d5c1e032391dafdf178bcee4f2793ffea3ff83c201008041261b35b5c06270180d3e104b3030f2f2fb3234747734f4f4f07733b07074b3f07070707357f35322265070f0f42b07012323770b17174f9b9b9b831c3933071c1c1c214f215151214301010142b8781a3a3f78b9797cfa7a7a78fd1883f878808080821cfa1a1c3818181a1c31c76c73cf4415c30413d34d38d33e78cf4400010410c344cc231b4673a141000e94a6693ce674042139514a9335a82b5a7105c5004030842198ce0008462ba070d86c8ed72391d168b62b14c4150a86c2a07052ac922a24d5c5407110884422248341a62150a80201148fd2) (b 499 (p77Rp32 7 467 32 0x2c519233e245294ca5fa3868d4ac58a460a122048c1c2488acfad0a5 0x1e0022600026c80d22490e0d924b3c21a492418340b04c93c020103609009028d91c00400468889801110c8001190070401ab2842015c4510845647040006c8e002090364704804503647048068036792011401b01304814140a00b004a1543138289d9990199888882080882009113b332033311110414011000122aa6020097fdaa0444) (p77Rp32 8 499 27 0x1e1c261c8e221c1a231c160b1e18181a0e0e131c0d0d01261e1313 0x38056a84cf45004e40a08aa13400a21200842b8c4e948cc85ade21084241120030aff0003c13d001513f003c4c9038000dfe08809f8282742fff00c13fbc013fbc013f8f0048013002800058088809002c01249866da86a512121aa54254a84)))))
private def hot:DB:=p77PickHot 10 6 0 64 0xa74db28c99248891fc7e9b23f84621404cd1e2af840ed368af22a2a29c8e1e62b1b8642ea401d46518c661b4aa1dc681f06a18a5b28076210711ec722a60f19ca21a67e1bcab180fb93c858a22026c5f
private def rpDB:DB:=(b 622 (b 558 (p77Rp32 9 526 32 0x4c0702c161aa1045520b85838172587080212d8d2dc171bab02f180b85d149c0d8581e0f 0x20742a84f2aa77cf16547c638003020823a584625a070b56982e2ca0ae3fd77af6dd0b71febbdd084de3db87aea26b0f0390c9dfebd9801cee24a0989659c619354225a606a0b1cf11c938173b0891b9b3459715a1c2857b4456da109bc87a390cc5fca00ad6a028263a428365050f4721941e6847aa41e1bc3f0a1e8e432844043b1a4e15c1870e9eb2c61814be5eb54392b975ce55f393166446534d990527e725418886b28f8b77bc404fd9084b0ccd79a3633922a24f0c602212c61814be5e806a1864d6795d005a321a75cecb216042f3163648fc2785a884b186052f97a01a8619354ad37414467a1598b1b247c442929a444d4b220edbcf5c276fb01109630c0a5f2f40350c326aedaad82895305bab7d84b01109630c0a5f2f40350c326a7ed27acb186052ca8f04b3cbd00d430c9a8d7748c3685c2ceb60aee0df41) (b 590 (p77Rp32 9 558 32 0x8705a1617bb08874706d85c3ad50b8582c5b0e05cef450ba250c480dd96acf32d0603017 0x15971efbf65893257472cd40281d09092ea1492698c700060410f475113143e7926f637a05d6bef3caf4ac92d89a7a4951cb3631c40280006041044c742a1f39092661df4757ac1ac174e48b2386775c7959249e651f33d01643be71ac3c0e60f18e5e9d22e4796300033c041124c50f9e0092b3f6423ad5029952e1e0d43e72123440d07767c1e8c434a1f49f9447f4419224bf9630f0a4b118c71c6be70efec006041242c758024acfdc7d5faf601726f4e0e715c534b188890f3c83d89ae31c00181048b27e63ec23266a3ab13bf40b63382f4b00a3dc6380030208688248ea5c798ee14deb829d4b184db18e000c08242203d63a9d1ce38ae24a8e63b350fa6348e59f18e14d2c6083f076a40ca191bf800302098ad226d5282a8cf14e5d5d005e554ea840060411f4f4b11be36c639184fadd599630edd58c638003020918543e93ec2a4635800c0824a22931c2154a5b547a8d61e145925462230c593f23967c638534b1820fc1da90328646fe000c08262b4d9154a0aa33c53a2c72baf961d681f2a32ae2499d91bd25bf315a61e072cd8c7100a0001810411184dcb6742a1f3c032114e7aece59635130555a9e18c6c3c45b1cb3631c4028000604104461742a1f3b563572a1e31c00181048c2545f4c145d9817daa02) (p77Rp32 9 590 32 0x184baf41a32c897560a40599c22665913c9a6aa89d418112c02e3046a18fe2264a0a2475 0x113bf13c8060b9fccf68efd4d22ece1a128e7921123acb9d74c59ae0030208654e088182a63b69875282a591d2b34d54be2e73547d8e12c734666c73c8cfc9565ceb8ca9c1987b194800c08208182932898da12270d091d4a0a96577b22e155f06c0060413208184aea2c32ad822385aebeb332afe0b997557924cb39992785f9b358533d1386800302082060aa8b1fd7dfbf4b06917648e1a000c08208182a64963c84be12c5f5f7efd2c1aed324b1e467f5973ae32a70497b3724ca544c99600302082060a98eda61c24448dc34a94152ca6c33f932f9a4bf535da39e41cf5973ae32a7059b9298a00302082060a98eda61c24448dc34a94152c9ab6f82e6b2d6ce128e6ba628818980060410ca9c1c8da618aa94152c66063ec7439995c2246cb5fa98f98200302082060a348bb38695282a58419f9a1b55accbdfa9aec63c44078489c34182a4cc091d2fc97cbd4d2ec94735c0030208654e0e46cb091d4a0aa9cc5fa9a27308c7800c082081828b1e444e1a2c4f45666fd6118f0018104103051a45d923868b13e80f90add8932fa5c8e768efd4d22ec91c340018104103054258d5669309a5bf544e1a18f0018104103051aec9162972ae5be63df2cb520650c8dfc0018104c829b54a0aa58cab3489c3474dcb34c140e95d387849ca458c3c95f2b6508ab8f2652800c0821e8891d2b6cb20afd394971e71652bc98892e4a73489c3400181043d2a5d2393ae63640ca1800c08219538341536747c01797294f3a94658c000c082444828fb9a6a2f0f9c5bcb942c65f3897f6f0132e0f3d18ae5fac3ce52910fcf2d879ca45264497f780822212c60068607e0c5d8ac638fee21a488b8191242614b180019e02087a3abb98024addedc7b6ea4ebf43e93f2fbcf269921646a48eb26cc))) (b 654 (p77Rp32 9 622 32 0xf240e0b42eab9927e19859127341289452a665794a170d305421722ad253670b05e76de 0x1039fcc1cca80400604128a8819990517a229880a288ccaec400604128a8873e4060a286cfa0030873e4105135449e85bc0412849c9bd38a0c14acf6003020823310292860a32f4e6ea5e460a38677595073c3a87923be0030209b14b26489cdcd4348323ab7a714001840c149a550b780825033cc503244e6b9f4040a000c082084c3051f013e27cef4e178f282a7ce6b9f7628282902800302082062614853e73732012050006041040c4c28e98d02a61119a7680d0a930c202a80943f239aa7500ad1e9616480d0a840c4d9880a9fe513c8e6a9d762e7c82d1109ba584a60342a40305144fcf64a9566493145c193df5376074ed4a64a21a4881919c5d3e40060410f084d3ef70c14b239cda8923c3a6eae9f2003020910d243822060a9ca8b73868b19fb67b59b3c232739e7bb0f03a77bf17baf3544c8168b5332139480060410f089d710d2445b9c34182964f1a7659e70767a800c082087d09119335b9c3418296299dd60bfe4642fb99339d34e91cf9c894d884a677ad70018104406926e58b6427291e113b4006041134dd9d710d24dc3052c52cb401612bdba80d0c860a2257b0f0b2e23df46270f2d70018104349042018b056e5b419c359b3a07baf3622450604b187902d16800c0821e1030530f03a6ec24464cd6e70d1649b3ce32e32bd8781c4a66ec232738503dd79aa0c09630f383cf8869240b45a4a6f800c0821e1030522dce1a2cab12f82f86b0573236427292497e281eebcd50604b187902d97079ed440060410f081d375c348869222dc3052c9bdd79b10d2450604b187936e05b6144e003020878422dce1a0c14b1b) (b 686 (p77Rp32 9 654 32 0x3206d4f4384acd1add702643016632964e489785e52e61a260e0825a9dd36f6b185cfa73 0x251ef6fec8f6aa24e4061fc82b716de168dccf59631514948d984a96797a01aa1fc8aaae92b78e4864149f9af90ef8d32899544f3b0324c2e9163001953d0ca893de9c40a4aa16f0104aa6ebf4b064d3a4f49a94453ff80292d2dbfb248ec72eb00181044ca265512052e3afd53dd8dfc5d2b91bbffb800302098ad362052a6d4fa7eebf2b2dbfb20392fa4b248dddd800c0821475f9092dccbfb206ef63e5ea497d9e747200302086fea594a834fee3afcc46e4925b997f640ddd4161e1f2f5b85bc7129a9200302094fca3afccc0146f51c8313380030209514a541a7f71d7e46a1920af2c02b7af77cbd4f3a4b80241899c2f3b2a0dc0018104a7e51d7e5a52bcb77652e4a79626847a98b1b247c0683cebf2303a3b8ea5f1b051c5bcf3b0324c2e9163001953d0ca893901542de0209424e4de9c51d7e8bea58c0008c0ee9c3227f9b74e691220a4fcb1835b21ca08a32c8ea9df001b6515a6f7a72a24f2a85bc04129a8c1516a6382ea9dfd97a7326a74892451c9048293f2c6000635b21c40c149944c28a893caa16f0104a6b1e0774fa9c36473e999b91031352b237f315a6d4c480a2858c000c08237a79245639148b1fb6144e7806810305519513295d2d254bca23423d45a78068103055192932959bb1a47289240683c2060aa32a2652b1c7d81d47d00d29a4fb16492a3a003020820666202a919456054c298c006041040ccc2a919028740a98531800c0821afb4d840ccc2875252930d2a4332498d8756d3ce7b237a4b48dfcc569b5054b24006041040ccd30c5147207ca8e6ba90b4f39f8ad32386774ca9113c677f61b910da64931a3eec4814b03a76a532545c006041100c153d8b582e8a9d3d46c8325a2034081828774287cca804006041040ccc828b901450e) (p77Rp32 8 686 25 0x39261b11271a19eaaa1bac77b1fb5b6b4bc06722345682ebe1 0x10f6c38eb1362c5846c3d830e19b0e15850a1cd7fb061cd6c085875fc29747305ae6c069125ff7a710351122a24f2a85bc0522b080adf5f60606edbaf646fe62b4daa50548d6bcc8ac202b7d7781813b74c7851bf8b8cc7c8ac38ad36a941510ac6b8056faef03029246670f5677875d64561015be06037c746679869ca52b4b1891584056fae689c34adb03029c1e2a25f2f978bc17a68c6b8c6387a0092b8869dfa47b313e4561015be0606ef3ace49748ac202b7c0c054012572353d94230f472198180be4330f4056b77f030112e8e60aefd80d224bfef4e2142de029158684c87ad30302b59eb2d635c409235915860602fe5dabbc3f5c83bf7ab0058dfc5c322b0e2b4da0602ac87cf5f2a8a4a7d40c06350c326b0fce87b6d34adad9379c569b55dab27acb18a8a4a5bef2f403543f91556abb39f6f6de49ed5b35b564f5963151494b23dadf797a01aa1fc8aab55d7))))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 147 95 379 6 185=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zw zPay zsec:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h32:(zs>=0))(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h61:input30 zP zR zg zh zi zm ztheta)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h66:(((ze+zo)+(2*zyy))>=0))(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h72:input35 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h75:input37 zP zd zf zy zyy zzd)(h76:input38 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h82:input44 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h90:((-((zx+zU)%2))<=zw))(h92:input54 zY zZ zg zw zx zyy)(h93:input55 zY zZ zg zw zx zyy)(h94:(((-(((zx+zU)+(zR-zT))%2))<=zw)\/(((zU-zY)-((zR-zT)%2))<=zw)))(h96:(((zR-zT)%8)=0))(h98:((zg1%2)=0))(h105:((((zphi-zT)-zzd)%2)=0))(h106:input56 zH zP zR zd zi zk zl zo zs zw)(h108:input58 zP za zb zi zk zl zo zs zw zz)(h110:input59 zP zR za zb zd zi zk zl zs zw zz)(h112:input60 zH zP zR za zb zi zk zl zo zs zw zz)(h115:input61 zH zP zR za zb zd zi zk zl zo zs zw zz)(h117:(((((((((((((16*zk)-(5*zl))-(18*zs))+(5*za))+(6*zd))+(1*zo))-(5*zz))+(55*zi))+(8*zP))-(6*zR))+(11*zH))+(6*zw))>=0))
 :0<=(((((((((((((0+(5*zk))+((-1)*zl))+((-4)*zs))+(1*za))+(2*zd))+(1*zo))+((-1)*zz))+(19*zi))+(4*zP))+((-2)*zR))+(2*zH))+(3*zT))+(2*zw)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zR-zT)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=((zg-zyy)/2)
 let zd30:ℤ:=(zY/2)
 let zd31:ℤ:=(((zx+zU)+(zR-zT))/2)
 let zd32:ℤ:=(((zx+zY)+(zg-zyy))/2)
 let zd33:ℤ:=((zR-zT)/8)
 let zd34:ℤ:=((zR-zT)/16)
 let zd35:ℤ:=(zg1/2)
 let zd36:ℤ:=(zzd/2)
 let zd37:ℤ:=(zg1/4)
 let zd38:ℤ:=((zg1-zzd)/2)
 let zd39:ℤ:=((zg1-zzd)/4)
 let zd40:ℤ:=(((zphi-zT)-zzd)/4)
 let zd41:ℤ:=((((-zs)-zT)-zzd)/4)
 let zd42:ℤ:=(((zphi-zT)-zzd)/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 8 0 217 atI).symm clauses derDB thDB hot rpDB 147 95 379 6 185 cK (b 38 (b 19 (b 9 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (b 8 (l zh) (l zo))))) (b 14 (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (b 13 (l zk) (l zd2)))) (b 16 (b 15 (l zl) (l zm3)) (b 17 (l zf) (b 18 (l zzd) (l zd)))))) (b 28 (b 23 (b 21 (b 20 (l zQ) (l zg1)) (b 22 (l zR) (l zm4))) (b 25 (b 24 (l zpi) (l zm5)) (b 26 (l zm6) (b 27 (l zT) (l zs))))) (b 33 (b 30 (b 29 (l zm7) (l zm8)) (b 31 (l zb) (b 32 (l zm9) (l zm10)))) (b 35 (b 34 (l zd11) (l zH)) (b 36 (l zm12) (b 37 (l zd13) (l zyy))))))) (b 57 (b 47 (b 42 (b 40 (b 39 (l zx) (l zY)) (b 41 (l zU) (l zZ))) (b 44 (b 43 (l zd14) (l zd15)) (b 45 (l zexc) (b 46 (l zP) (l zd16))))) (b 52 (b 49 (b 48 (l zm17) (l zd18)) (b 50 (l zm19) (b 51 (l zd20) (l zd21)))) (b 54 (b 53 (l zm22) (l zm23)) (b 55 (l zm24) (b 56 (l zphi) (l zm25)))))) (b 67 (b 62 (b 59 (b 58 (l zd26) (l zw)) (b 60 (l zd27) (b 61 (l zd28) (l zd29)))) (b 64 (b 63 (l zd30) (l zd31)) (b 65 (l zd32) (b 66 (l zd33) (l zd34))))) (b 72 (b 69 (b 68 (l zPay) (l zd35)) (b 70 (l zd36) (b 71 (l zd37) (l zsec)))) (b 74 (b 73 (l zd38) (l zd39)) (b 75 (l zd40) (b 76 (l zd41) (l zd42)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row12 h69
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row109 h72
 ·exact row121 h75
 ·change 0<=zR+((-1)*zT+(zx+(zU+(zw+((-2)*zd31)))))\/0<=zR+((-1)*zT+(zY+((-1)*zU+(zw+((-2)*zd27)))))\/False
  clear*-h94
  omega
 ·exact row10 zm ztheta
 ·exact row5 zm ztheta
 ·exact row23 h50
 ·exact row14 h68
 ·exact row119 zh zi zm ztheta
 ·exact row107 h89
 ·exact row117 h67
 ·exact row16 za ze zi zm zo zyy
 ·exact row118 h41
 ·exact row127 h76
 ·exact row111 h74
 ·exact row114 h25
 ·exact row11 h52
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row15 h49
 ·exact row125 h43
 ·exact row19 h30
 ·change (-1)*zg1<0\/0<=zm10\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row3 h73
 ·exact row108 h71
 ·exact row4 h57
 ·exact row17 za ze zi zm
 ·exact row113 h30
 ·exact row8 za ze zi zm ztheta
 ·exact row120 h21
 ·exact row18 za ze zi zm
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row9 h21
 ·exact row171 h92
 ·exact row1 zT zf zpi zzd
 ·exact row6 za ze zh zi zm
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row21 h51
 ·exact row126 h83
 ·exact row106 h30
 ·exact row110 h30
 ·exact row116 h79
 ·exact row7 za ze zh zi zm
 ·exact row130 h80
 ·exact row24 h48
 ·exact row173 h93
 ·exact row132 zphi
 ·exact row13 h53
 ·exact row122 h82
 ·exact row27 za ze zi zm
 ·change 0<=1+((-1)*zR+(zT+((-1)*zx+((-1)*zU+(2*zd31)))))\/False
  clear * -
  omega
 ·change 0<=zR+((-1)*zT+(zx+(zU+((-2)*zd31))))\/False
  clear * -
  omega
 ·exact row104 zR zT
 ·exact row188 h96
 ·exact row53 zm ztheta
 ·exact row33 h13
 ·exact row26 za ze zi zm zo zyy
 ·exact row66 za ze zi zm zo zyy
 ·exact row189 zg zyy
 ·exact row144 zh zi zm ztheta
 ·exact row145 h61
 ·exact row166 h66
 ·exact row88 h14
 ·exact row141 za ze zi zm
 ·exact row138 h58
 ·exact row51 h3
 ·exact row72 h47
 ·exact row42 za ze zh zi zm
 ·exact row98 h44
 ·exact row56 h20
 ·exact row31 za ze zi zm ztheta
 ·exact row38 zm
 ·exact row58 za ze zi zm ztheta
 ·exact row57 h40
 ·exact row63 za ze zi zm
 ·exact row64 za ze zi
 ·exact row65 za ze zi zm
 ·exact row137 zphi
 ·exact row190 zR zT
 ·exact row45 h9
 ·exact row41 za ze zh zi zm
 ·exact row43 za ze zh zi zm
 ·exact row30 h23
 ·exact row28 zT zf zpi zzd
 ·exact row67 za ze zi
 ·exact row70 h0
 ·exact row29 zT zf zpi zzd
 ·exact row47 h8
 ·exact row50 h38
 ·exact row75 h46
 ·exact row178 zx
 ·exact row44 za ze zh zi zm
 ·exact row49 h23
 ·exact row48 h24
 ·exact row74 h29
 ·exact row146 h35
 ·exact row68 h1
 ·exact row54 h9
 ·exact row40 h11
 ·exact row134 h36
 ·exact row71 h45
 ·exact row93 h6
 ·exact row77 h7
 ·exact row78 h8
 ·exact row95 h10
 ·exact row96 zm
 ·exact row97 h12
 ·exact row79 h15
 ·exact row139 h77
 ·exact row84 h28
 ·exact row59 h46
 ·exact row183 zg zyy
 ·exact row90 za
 ·exact row92 h4
 ·exact row136 h16
 ·exact row81 h19
 ·exact row140 za
 ·exact row37 h4
 ·exact row69 h37
 ·exact row99 h44
 ·exact row149 h59
 ·exact row150 h63
 ·exact row151 h77
 ·exact row182 zY
 ·exact row187 h112
 ·exact row91 h2
 ·exact row148 h17
 ·exact row80 h18
 ·exact row61 h19
 ·exact row83 h26
 ·exact row85 h32
 ·exact row94 h34
 ·exact row147 h42
 ·exact row86 h45
 ·exact row87 h47
 ·exact row103 h65
 ·exact row186 h106
 ·exact row184 h110
 ·change 0<=55*zi+((-5)*zz+(5*za+(zo+(16*zk+((-5)*zl+(6*zd+((-6)*zR+((-18)*zs+(11*zH+(8*zP+(6*zw)))))))))))\/False
  clear*-h117
  omega
 ·exact row180 zU zx
 ·exact row181 h90
 ·exact row185 h108
 ·exact row176 h115
 ·change 0<=(-1)+((-19)*zi+(zz+((-1)*za+((-1)*zo+((-5)*zk+(zl+((-2)*zd+(2*zR+((-3)*zT+(4*zs+((-2)*zH+((-4)*zP+((-2)*zw)))))))))))))\/False
  clear*-bad
  omega
end AgG
namespace AgN
private def atI :ℕ:=0x3ee7d8fa9f43e64dcf91f13e07bcf71ed3d87acf51e93d079cf31e52fc790f19e23c2780a59df3bc774ee1753b6768ec9d83ae758ea9d43a6748e89d039e738e692939872ce51c939071ce31c538870ce11c13806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd315434a690d192124047c8f11d2384fc8d9332a04688c91822e4588a9142264488891021e4388690c2164288490820e418829042064084a093124404800ff1223f84808f11c2347e8fc1f64f8b50fa1f23e07b8f61ea3d0798f21e24f43f8f01de3ac9e0ea1d24ec738e61ca3907193a1c4384388700de688371a13401b43606b0d41a4340670cc194320630c41843005f0bc1742e05b0b43806f8de0b21602b8560aa150298520a2140278dd1b81382684c2624c0258db1b4120238461b23606b845088358218420821009703f1aa0f81e83c0760e81c83806e0d81a0330640c41802f05a0b01582a0520a01382604a090118220420800f81e03a3506981c0360680c81802c0540a0130240440800f01c0340600b0140240400700c014020d200600800800
private def atoms:At:=p77Pick p77GAt 11 9 0 300 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 9 0 300 atI
private def clauses:DB:=(b 157 (b 141 (b 133 (b 129 (b 127 (b 126 (p77PickU 10 7 0 126 0x709c66e1b6711d0040661c8744f1d27510a420f63e1142d110448c431844138504b0341193a159da721ca0b8386b1cc2b9e20200c0f85a289e66c9c0070681a8bc16060368be080280d9ce2c8d6361d80681e689d62c1685b9ae6c0d2468ce341324a1264a9340882a0b0dc490400e9dc77806208000100a038180f042200ca489e4210ac3511c69824098025c06c781be6a1aa6f1e8219ba41106691b4) (l 0x6619602)) (b 128 (l 0x1c06e02) (l 0x6017e02))) (b 131 (b 130 (l 0x5b16a02) (l 0x4089002)) (b 132 (l 0x6819e02) (l 0x5695802)))) (b 137 (b 135 (b 134 (l 0x5394c02) (l 0x2589102)) (b 136 (l 0x5081202) (l 0x2449302))) (b 139 (b 138 (l 0x5013e02) (l 0x4c12e02)) (b 140 (l 0x1284802) (l 0x4611602))))) (b 149 (b 145 (b 143 (b 142 (l 0x380de02) (l 0xa02600303)) (b 144 (l 0x6318a02) (l 0x3a0e602))) (b 147 (b 146 (l 0x5795c02) (l 0x3308802)) (b 148 (l 0x5194402) (l 0x6418e02)))) (b 153 (b 151 (b 150 (l 0x5495002) (l 0x390e202)) (b 152 (l 0x5595402) (l 0x308c002))) (b 155 (b 154 (l 0x6719a02) (l 0x2248b02)) (b 156 (l 0x2388902) (l 0x1906202)))))) (b 173 (b 165 (b 161 (b 159 (b 158 (l 0x1785c02) (l 0x4e13602)) (b 160 (l 0x3d0f202) (l 0x3b0ea02))) (b 163 (b 162 (l 0x5d17202) (l 0x9c2600303)) (b 164 (l 0x6519202) (l 0x9a2600303)))) (b 169 (b 167 (b 166 (l 0x5996402) (l 0x6118202)) (b 168 (l 0x5896002) (l 0xc83002))) (b 171 (b 170 (l 0x2288802) (l 0x2308802)) (b 172 (l 0x5f17a02) (l 0x1505202))))) (b 181 (b 177 (b 175 (b 174 (l 0x9e2600303) (l 0x3208802)) (b 176 (l 0x5294802) (l 0x1f07a02))) (b 179 (b 178 (l 0x5e17602) (l 0x1f87a02)) (b 180 (l 0x1e07602) (l 0x6218602)))) (b 185 (b 183 (b 182 (l 0xaa2a0a62901905) (l 0x4390c02)) (b 184 (l 0x1304802) (l 0x3c0ee02))) (b 187 (b 186 (l 0x2509002) (l 0x2489002)) (b 188 (l 0x2a8a62901204) (l 0x160501203)))))))
private def derDB :DB:=let p:=p77Cl32 10 1023;(b 701 (b 445 (b 317 (b 253 (b 221 (p 189 32 0xc6523d0e009d1811105fe8c65290e3c3209c38648c8708c1a62b0c82c6e19186441c38278bcc8705322830e101bfc330bacec37385a12e19036adc20666263b82940f0283e6b95634994e18680d7bd9f8b0082f83d07041786ec320c266870e4886a0b86444ac22365b84666f708d55ee119afdc2356338460ea80a0cf0e1199c9c23364384683c0c297509850) (p 221 32 0x1961440044804283fc3f61818148767b734c8fe0068502540832dcb127c836f97b71d019db4704834b24321c51f558225120146af07fd10c11b2c13324486705443c1bc420510368814480444f1711bf04c740609ec8bbf9f5c501609c02c342e822b6a8e0a218e0b6c0b14e03a43321468f06538230f24f9621820ba9f025090ce7b5928c7cd04686855764491166c2a0e581030df969fc8071b35e81420ce853dc905662c129089662e1d096e1a09792bd88609f85bc09f5233836c077860418ce64860e031201ba052cf86146705da5448380fa4dc376346c2a91087faa3c6530243fe2c9c0b68a08ae94c023e8034ab467050628041494587500a250e580a26e1c06414a7872)) (b 285 (p 253 32 0x1ed77f0d011f0c6bc5dbf8ae0be2ede1a01d73f0d00e75f86894bc22070938e438021124370ea4e43710a2e4370071607e22a065f8667065fc34594befc3535887e3a4aaec77052062373fec51983e442556fc46071154ec3803abbe1a0d7e02b1a7452069d49f0d0f62e5f0d49c46176e8f0a340302ffc33531f864a5870c80a975e1c00092d422320ab4d8529c307b933d415fd18c11f471d9601160308c463eff8804852c14711f915c25ec906) (p 285 32 0x138b1305d31601a2979f86a1a820a1201d51a01cb178f86a41f46dc3206dd77f0d010762fc340d698d10e42eab33c3901112037328f55fe229ec5f3e1a98eec3229ea2fc350caaf437465fb61a03a5ebe1aaf8075e872a49f05a1cb899332829a160468548b00857e24ca2e2747da21c8088981ba8efc325a006c10e5376a0a439391bde1a18e2c3239c070d0e450ac3f8887265bc3448ebefc350f863543fe0768ce))) (b 381 (b 349 (p 317 32 0x3e00a5e689052c43b0112011e9cc8788248bc7091121119a43e212c0481214487a6785b88eb758013d1209b7ae5202424005e624486a782a8fe23029ee518062425c0bc1ec4803ee0568f88501854a0cb7042707c070c3c31841ff96a0bca2420189000850b851212ba6dfa8f3e321b82b0bd78a80e0c3c58b88619211fc288bd0a0ef08f986860f04ff10c11b82eb61c862ea8f8680dd0402c88908042870112087d830623959c23c0448246ba3c289044581f86aca527c340a3fb218f4bb8821be19e290ff8432e2861ae1acc) (p 349 32 0xa55373b9116069921e0b0a2c0631143603aa2c06998c0788818bb2fe1a0f8f7e885e218771957df88a0ccac3fc3507c828afc470678d0ec2e14587833988a90cac1fc45583b846093a5a511f892d13bd5bff110860f5b3e21a869baec4736ff172622b1b7a9ff114a8d2230e242636506244812e4a23558928cd74389120c84f889e218468a4bf115e195e722380c0ae83950f4680400bc2190641754781f3d0c051cfc580500074144dc580c640bad0720dc070543890)) (b 413 (p 381 32 0x4afc2510ff5143efc20161f0e6d81210bfe1186611b4a59f9821981f8d16072a00c04298a29218e1aac281162408e0023a835d05f9d0e2498545c19510dfed4c1afc317f852f108fece514052760032c48060d80545c0090103800241604c80408f02ac5bf063dda4281c3c37a7b822117ebe85e33fc6f9b984bfc2ff8ca5454127457df5057c010b2498531c1d1057c4ec5ff1507fc44443bf3d0141a0c39414412fff1004e11201471fc32d360c90819e84705fd809d93ac2c54c38cc605680fae890ae09407a468b1a15604f60c81235c71b911305d316033bd54f39120127c61bc440413c0221c480531607e1a83326e740d122c03ad50518434060fd5a8c14b08700516ff0d90c70d861438518ac38d025ce85da7489d463a923069b82707ff92ffaa3ab71e8ac3580c20860a6192a302480a79a1de8108447ca1604a8742839320d54607d65227e428f3a2bef8884d288fe786c11b04e8ac82e9e0868302a4e6dfe11c28f1828c25b0247917df88a0a233c3b788608bc60c02e98b0) (p 413 32 0xf9420c08906be9830e1c005cc2c19b49d5143227f2806c10576411c4009886de305460441f8b3f11be3ad82f0e4ee12bc107ff34d4235941383fc844fe20000d57478cb60421a84c533e75a043157f0cd6042b146047820db1f9b349cd9ae0ee1248985040ac140e94d98e0aaa84be64ffa849e2a78d9ab83fe6820226fa917e1607f81c888933e618f9e80a082cb86079b00894a019500f1049e0588802694109300a10d306ce506c08325c1a2af270f205ce39828865ab0cea963007197aa4893fbac8a9b3204b83177d105d830e828c3029ce0f2094bfb473470728ce8b1f866b0268affbe1d6c2c09c6320862cac86da4c0a387868187efa49e9100bf80808588d5a180c29300c84e04091ffef89321010d061411c466d170509a1ad5167f15520319b041acd44504408baf9043698b2aa8cb7fc61170cd0615c228ce854430df558b0497fc70460040099c164195b3d890dfe137be43efa0517a7a8459f8d68a8703819a0aa5c8277ecbe5b0291fe254161b000a3ddd6578d15140cd2bf4002a21c7353cdc08339c10a6effaa0471642060810a4cc70705e728ff6fe41b0431ddac30cb41810221c55419c31491475fcb1cff33abc314551834624cb3139c09ae838701061c99d0e840a6e0b6187186882d922961911f8028e2c259c50a36d49218a2bac)))) (b 573 (b 509 (b 477 (p 445 32 0x23d28d1f501e6094210fd0839477fd469a8a30fcf91d4c197ea3f1380291626dca17fd7d88d6d28a41ff076dc81520438410022013a8cf70672f37cd5c11411563481ce001217f49817801d49c191601030b2901701843850126015847fd53eb0f371c0f10c197d06754105461de2e35cd0792cb9db2cd1c904106115e1881fd760d41b2430c8104305123ff3160f58021aff4c539810f79658a7c6dec12e08de1cf669830c0903fcf872c5d123c22498535c19e437f91ffd8ced694e56ffa539414d70eb2470485fc56552060c596b17716324314565918a23fe696e8a2c21085e42a078608299b0d0046cb22b8c0d20863c68820887f8c7fc27aa48441c80db7a2acc19c23fc420ffee32913f8bce5121d0368584e4771b6a591f412719421c80432790c9041061044cfc2943c5a6044ff3b0dfc44410d4c4641df0313bcf9a5422f0fbc19f571190672c10438c304800514a9fc6b680436d464c2cb2a558850a3409110d1080bcd0922e081861428342cda020e6d6811c5b70c020d374c3c202c18c108e7b604346905062c443f1a3c84ef0d51087c81df9881f4507267f045de51581227f4c3235003b4105b14210713ff0c1ec55181aa02530b01251195032601c4c7fc77802eb07d25812ab82e893c0be425e8a8e59822e33ba01c3800a6400b5605b853dc166f760b7604f24909783df0f7e9e60865be8820825961ae1d219228b53428e2c218e40a01ea8218ece618a2ccc) (p 477 32 0x1008390435d64ea48804d000a15287a21c5d57e5b86285c19fec9a13e47f833e5a023b72377168ffc8fe09fa51823b7c251fc1c1b422bfc29b8423fa53945495556f886a1187e1788c35fc211e46df84ff1aaa087608085bdce8c8f00913fe19c601499e9804583025419ce084043998d1bf014ed3e8b7043164d44444463f13780077c56c21f5905085dfc1a108412c31c71590499434581e8069833409f851e058011d1000f025538351c10b27032410418414444fc09e70d060422483f014526c07430a640af067b836928aad9e18fff8c16e29fe1131f8a2a0c0abdf01448029028c809385970087fe1afbce98b05de6629fa0825e46f9a2809b1f80d8648208308c08e1f827c27b03392b50e264836eb4583da0cb833dc163ec089ce8458fda0c09931c1af18459fc124f88402e64908a4fcf605d6c3241041743165137f04f84f60499ff6c281065e58b3a1c344024509ee18a2a6c8817b9921b9a0088fe63839821820832907f80ab0b9603844fe8303395a1066d981063c1ad6638b00ec0d1704375415341891ec1488054c0e3c644806504304aafd9002f8e153f3c1ace614189020c283863d1832fdca8339c1023fff884168ea85419f065b821d688245fea90e846c21ce2ee29e0b618a2acc)) (b 541 (p 509 32 0xe7f3b0dfc52f0220bdc13f1113501f20409ac06c583364b82745fb160c1661e05594e1c3ae290280340780959300a7c2349bfb6dc08325c199270b991d2d01030759032e0920bf05584f1d21bbf043a1d3810c754307d0d5616859ff4217f60ffe6a12bef7853908468a823a751bf997f154106c76408e2d427b06f966080114f583168542e267aa01420ca81069382c02ab699238253fe69a08a28f08bffd70a6c18c9c24481a60c681c694f1d6c053950693827d889e20e780380c681ae04497028c4a34dd1e6b15ff2c55fd90530513c2a6604706d4c551853d1c2db1684fb720605d53e0c09102041a6e082d5dcce11bfe358f1f1079f1053709c49fa8a0aada68820822fff0d0a8c8a7e0b5f860a62a8c5c8d828aa09012a1ffe0f25acc2732a207ec860b2bb0208044836021a06135e3d487e64020710316069ad4e0213f0224b810e14083066419b5dc1d827e12fae9ffcb7e49821c60a62243891a07081b8b0f54029ca834dc19574881123cf870054c29167408956fd27253b09806d9204e6fed1a4438339c3042d032f63813bbbb459b066b82ac087453a99a04bc3d9175499f0a15171c25f74218fc44c44fef03fc8cf733d051800fc4020c4e502249afe80089ce0d070504104c267c2b58461f8d6457de3f7ea3494197085bc4406408e6efa842d2843f1853f1ac32f90f3094230a3e02afa158ce90b4733cc671d6a) (p 541 32 0x532962e025e063c02033a02106a901326324c071126f8a7d13de906082035408b3e041d53bd4081065c1a0e2883fe943a173e25042234c2158bcf08fe948058fdce3984af28203c2561c022dc976e22f010686ff25c14e2cf857e23105364d87a020c381026d271c081021350102842ab4a3877b36050714b1010e5400000d6c161c04343cd80c05285df9d320e7874f8c26a9a58fc232e4ae0bbf373bc267c2db8c292971894071c002ace02265a5402467f34ceac4041c16a6e14b70e25a409f034182d5cf4980573c517b4e20870c219bff4d61499fe9c58bae4d08d2077c0131c18da5d005c4c58304a7b01026b831405c06200050ab5783020ca83042a89f0604d8106c3aaa9e66c6b2c8a90a5fca9aa0ae80e217f08e4b2b303120e2a124eaa0e366a171e0a64060546c0634a831dc1037c0853e2c5c30030d8b469481fe7b860546c0634a831dc19011e68f7c53e56f20c3067fff945c0b1023b82040208272a26812c024c13988bf8a27ffc8359e18319abfa08609e186086d82c30215381870cbb1020c63602041930a96199028557040893bb41a5023b8209c33a322402fb8c212fc69584625043f1bee20fea758d23086a5167e51dce948ca30cca))) (b 637 (b 605 (p 573 32 0x4ac90a071fd02fce94e09a85be20fbea863f63bf8c3e26ea6b22ba26a260bf88ba8083165c58916242872418093bf5d1a5b29d370d1e4b0e62051fe76482ebf5c70d5150606491f318055207c25f187cc1bf35030246ff34099520a0b3232614c7048c5069a10b16850b53a42ff0e0cd9ee08a9c921382e813d1fe518219720ff2419e40f0778829f440725904fd4ceba22e52e4e338dff1ac67f903fe8c27fa2a0887be84ab2a2379063e04a789b81fe26fa494eeb8219095ac8a5be149486592386296182cb0c0816053d91023448316067324e0cda0ed88893be0efb9c8847e2af9be8b9b98843eaa0217feab107fc00d69df453f8ca30acf51a8a08a22fe0f25893f8cc80786282c8e6a22f36aa1acc098d8afd631c3e7e0e40aa28af8bcb68b2a313c86093b8ed83718b92092778082a821aac2ce4ac50c604bc99506282058e05b8545c1167ec878676c81464c08331c16c59fc8afde3dd145955043142103743c536064a40503f3c146804785040e6914640ff014810ada142832e0d270f55587f11018a574701420bf31b8c5181a47afcf60c5150e0c7910280192ffe90500afd1ee098bb60a24ac18a9f865971fc418b0860831a8c082ce8085bd8800c50c930090800438903dc0f50244782b8b4ca0e0840455f8316fcd8b028415c8e738377c41bf8a7e44f7a9280f24ae48298218e2c21b66864641347da2cfe4b61924862821bec) (p 605 32 0x9b416c16c51a7f28e1c9942b86bfc10410c5558102dc2b1867dbb9a6f4a7042c3424440a183c9eb4980c8855604081263dda13e9478185a0197069b8222049c43ea0a340206126352321e8f060a4c0225fc51eaeb003a211103fcb70481fbc4bf9d33384a0097e1d0082f9505043ad50487fd52c92c72457c674cdc58c90cb59840fe22fe10a939e0490804aa8218e9de324a31f0c0831e4f1b80c4000a040c5851c5be834dcd8bb06f1cffd0814f04334f1f78d23834d89072675227f54314105f0c7ffe90414181020189912054e17e7010b06152d50a95271c049b3f8008045d1cb12b4c704c237f0ed846e0144401d0c3dc50551c11c63056181e98bfdf4690842b14863ff71241413d429fbc23084229fc4dff8039205e720241fc6ba8e23d197387082cdb41e903e9243fe8b0a00e290277ed7263c28e0036299126517043ffc10fb66d5623810419df043207f45810064299025669986888012b7fa339c3813043057043055843227f0cb04d1fd160420170c36411c32410491fd58c5bcb38a145de9243145718a2c6cff04b83f8179041a1bd12991d8338c40e28590a60897f965822b3380c020923c4004542092b00488bf86fb0e284451754b8302044af6a54782cc7419b4dc113bed08a3f5ac51fa803295773b5e46fd2504615fd6138565087e3db421efcf729ca39a42633c49fb43108d6338e45202851db2deb889f8aa0658718abf8401259f38abb0212e1d20925825b658748659efba792e8a6da08638a10078a7823a618a2cec)) (b 669 (p 637 32 0x912ff04d7fcf0c24d5b2905b14e6150c28c4bf8ea2bfe2112088f885fc843118d4506489fa64e8f1001322f20c19ae0968a151839e24583ae1810e1c1c03c2e7c2a8efaa7ba7aa6b3daf4869aa9e030e30038c3fceb32e1127f53a729da7a5b89bf430711bca260a170d7e7b9ead7d43d88726ec6c1b4b43052c780c54e541a4e1c91a4d6e1362802130222991a5c0a0e0c7020c108544be000604186e414c8d2e0537043ef488503fc44f012f117cbff1110bfcdc5441410415cbf432ef38a08644188e1c7000ec114546b6d81187df20f7fe14ad42ecc29fe539410ae080bc60419310fcc0e00264954215271c3f07efc3c4f5024c738ed802c18cb0c1043057604210e4a1fad2718422b03ff286df00f636c42561410eca5ffc9bf8d23a821c2c10410d81020c7ffe0c7810c00eb25d2d37041819209003a20c787da54060160c4a2e0a4212fffd147e1004df08b3f0d46b3d410c9ec5dc9afc07c608e00d177f063418b27449b7867c1500e085071035e39068b87060d9423d08110486fb0214d7061810385ea0080c7812e0d30296cc08349c13cfe21443b2a34319840fe46199525041c71e4c1cf601808b0ea9105f67b820863c6a8fb893fab09e4ba42439bbd248628abb13147f7e10c76eb5613ed78014304914115f0430770db60d30d38412c91c15d52431a7f0a28fd8c34410e165960c6d213ac4480695f10485fd518518d34184b7861eff15260410d16550c7ffdb0cf3432410c55cbaf916124314569808639e0a2a9a5ba28cff980143062860d35ee18319218a2bcc) (p 669 32 0x10412abf4970cfc461fe114c607623ff82502a52cfe13e4c5046d702407f6a00f834b641a331c1eb32000f6d3a121e057468fca2cf1d34e5d4175848e60535ff84e87462b823f483466cded4a0c4992dc39f19db0e019a46ff16cc0832a644bf683029af2e877e4ffa8175ea16f9d9480977faa0557d683105d00b3e0281171b6a35d5f032c08085a47da44080270a04183368b8207dc9020cc50aa08005420c0a53dc50319a018e681b13c445f5326b877eb202e642222e024403c64970c0970048507e72614d75433dff0004410e1045efd60cd8ce60424ff600076b46804065842d14855f8cd619423f9d0504fcfc20cf1000c18cee8314525795162c10401dbf0f13f01071490c11ac2410415cb5c16187587bf6cc7bfcf6a065a51fcc5059b3c3fe413ec8173d0dfb02f9a60a4ec00658900839248ff7000e81123a9017a638218e6effb8202433c1822afe1be39ec0a4bdf8de1177e0a0effc94a08b7a2bb07063c1879e2475432742a0e0dc01d87e92e26f8542538293b000202042da32440742db0be8ac0a8615fea149c21f8c59fbfaf4102333023e877f28cbb3a4652c0a))))) (b 957 (b 829 (b 765 (b 733 (p 701 32 0x6a082081f1351fd4238ae9cc08502c4144020c016c28c0833a7386097f2d29a80a9f83620198c0927f9c20027887c857c11ecd304525ffdc111ff098977a4954c60497ff70490015d41417c15491799df499112780bb902fa04fc26c930bbc83bc950c101952b0e01099ff08d8bb54239940878dbf1ed251486bc921ef633f0b793805fc09e1ff641de41be4960c1e41387f35d158133ff04330109452393e76514e614ef3366c91f050e092e092b42c82282213f0abce19cc09c9fb00280c229abeeece19ad0c7620e181763c2811e2c2a54204ac745c17f16431e50dd9e82c004737d1c7f0db4d99117e52c3e008de10f552400a6183f32a6aa8451fed229fc6d88ca52d476a0408130092e12a08002002558d0e73d26e28b881ff0c41fdc709c83fe127e8f5e8a06857f005f6c406c47704a5ec61e29f1a790c7bb4a3047ff80440fe20b04a1163ee09449fa4652a6a485237f842208c815f460830263824bfe247ec889e87d00ce1a6d8273026cfe624028082f831111f96c09bbf3d841cfc6eb6c2515fe53541107f327f0470673ac04556d5433981137d4d1df13709fc4b821f31012a0a5cb2e0412c064b821873aa0a308628d1f9260238e2860b658e3007e62870a218a2c0c) (p 733 32 0x630b75a1216a45930e341872a0c083720d3706a8e50c14635e754c452d4b2844fc1f435185805263ccb43ef25bc4a40659312641930760a460e35b017a040a2e081960f99518440012b51625068cf706784003c989162d0a8ac4830020bf8541c301194c5aa316010c011c92a044bf1e18021b20c08726152706725ea6c08900c068f06089867e04c81569b8e112ffca642dfe501d7e220904bf8d004e6a32846c2bacc08f8f3c1d67e8474502ec0833dd32099f2b92209285c04081025f09b02942a6e083404023832240f51e618013784d814a15373c2a3a7e1a5080384716c862f9ee74945e8328e4fc4d4104104f101047cfcd44749811984ee4042460e0a8c08300285ef3e8b832088ff9911f331c508fe10e064fc623085350e3af2a3418b5eec0971638000911d07047d102e4dffe5c0813fbcc96e0936212e0320ff986c156640e04d81020517041b108322890d09e8f0610296220ce871c29fad26041b2e5942df84e131ff11846758800f0439f8c3b3f4ac2867117e3dfc627fc233c0ce5073f29c351a66555413a3f1006a20456217fe0ea421f9ea0a31f801821a6100000f8bcee19683023897f844a7e52c8be382711d840120a35a6c093560408121e019708164034adce834215370434594415610c51fc3c471e70c738a1730c55c31510c515d618dfba087b8031818272de829ce18293021873aa0a30862c619228b402c1e3c648c00a5879930a218a2c2c117c33f13fc4f2f62c23f4077e230d7ca0c11f508fd9404615fea18843f1a44ff846cc81e319423c9ce54079f100b72cc652c6a)) (b 797 (p 765 32 0x9c20da382083ec22efe100ba61f0207fa86a32b3ba4350b4e20fc21188bfd843e14beb4883fc8c3965450897f111e3bfcc2a7c3548428704b97b4e31d4aca8618f2c91bc823cc829f580bee819c40e19faa18218b2a20a614018cbf830080920d2a9620fe286c8658628ae3271b061c193ffc18f02e60834e1508341c140055ab1a4ef8b0010789723a9017a8bb26df8c820daa9a8833e66a414ff081fe2cfac82bbeb94005303d4a5f614b70451d7f87d14501005704174818f2c68055fc35581b927fb84ff1719501c211ce6fda2a8a70836beb8fffa20ae0aa1d4019d07ffa4c68b8864ffe0d02a7e0aa282f866b024b2993ff821b2124b4419638288b2a4c5af08268ee84377f1147144c630508db0beaac2a17e6f6241f98a7e4202241ec0a4ca230c30b831bac19ce0fb9270c90020518500537f2dc1b15f0b119103270525260131784fd827cd215f053728c13003c57c63fc72cf99d1868833c10d1165558d07142818f1c44c020c58b0e15989020c09512542aee1c92fbf940800e91175db94e0820824af8fa09258032a295006126419b0229a2c61b8c0842189807705df09fed121e919ca1085df01d4029c41fc42b08771286a9b69a58002f0a61ce3aff2823b4f2a18e0b2bb17180f0656fe2afe482c87196c0a31b0c381220c3805cc87c8760cf704005960072c940c8c88043ad50700831513e11592105477543c6ccb6430c32c32de6455ca20a1f8647633706c3b5c0e3a6930242e18f0824960962c21c72be428792e8b38e58218a1302be09618e1cac) (p 797 32 0x17438411a5a3385250641754585e0f0105358b0875708c14e1f0cba44881a010c981105d7160a11a37e21034a75fe8dfe2a228b8ebc42049d184f11010c980f01d916112dc78e21021b2c2c13a62c17805944a285819e25e7e22968e4cb0f05203ae3c1339c0a07c8aa00a64ddb0a050813dc732cb72130e6d1a01a33c3f86df1503a078f53fe2a82885f8ece218277a579f88a08bcb0a00ea8b0a48f4b9f10c113104c15cff8ae5a157f2d45df33505fd4c46307826f88609e610582c48b0395b372d0c028d1e0365b68535d8ce4c581f86a0cc9b2100c38b0))) (b 893 (b 861 (p 829 32 0x42bf0c7ecd1fcf5432188c548b3e2a07267e4400431f045835b7f8ee124686fe271941c80005987e11071e0088a311793a31dc1a87ae021a83123c04c7ef12bc431fd7d52907f25068ebed418ee2b14e02e04152d0832e0cb70620d143e9b30a3b82115bde48fec86a8a4b020a0e0656a548063c096d0881c2c8104861498ee2cf0fd07fc97cb5c76045ceedf208f2c6300259ebfa0bf92f9e88ec0ab1fe88fd86488ce2efc1c53f33190442ec59f569e318aafc07c30eb1980616ca09048a34140ff745f106646702a2cfc7340fe329521bf5813e3198d49183c040c118d2a043f110e2b822aa3ff943ee32331af920788fc6303c4968206c50d0) (p 861 32 0x3203200f52c9a3b820d683fbab3921dc31a5f9061b0c708760db1231c13c12e2424021b202874101e889844071912140960c7108f1306844130c21073d0d0d89c1950e2d083d2649a70a46ff12242a2e2bff117f12c8e0a81145b417cd625f6560b2004459b0674098e6b6c3b18801f062e1d096e32d4081ed301063a14e96e0426bc3ce497e11f64982fd6c040e121f164a0612325c050fdb10d9b100b7c176904d62c32cb0c58c32041fd626ab6d29d7c3498128b3f108cac10fff74a60496d088163f42440e16200964b8216072a3607a6340271835fe0863a33c2094c167fc9ef91101253fe3ba2479e4155c8929c4ff945e21791077eb3aa52029efc1c288050dd8529c1021c1e31401c66424ba1243a1678a60d41c1fe8516ac19d25db4bab21a96460a2a064c37d514c300835208c74982d4f888080839dd300078f848a819d0)) (b 925 (p 893 32 0x9c9081a7b12471a2b70044d911a03830da4cd120817f046de152bec771b17ce0708103209cb637d88ecc2883c0a3840df64ba98af091eb7952de85714c2a1e1c6fb19c574214069eab2d3e857004b8b20d08b01ac8191b0043cc48f0164100030a911a0b458f10f86899e39930c03224390393330d309207746a804c3dfb6243bae4e2d541c0a0e4b3ea4f42c1f5a06482aba983402b64b06be78983401a50b8c415d3e88746ce48370505fefae04902b820c0018d30c8004acf878611a923dc12bbc823f06e8e24bc9417e80c4a244805916a064a7e90ec092c3920f07041da6910) (p 925 32 0x634190c4a4045057920689cd28f820b8cbc6326601844e478345590880d55f43cf1037d10e19e80a04be4f41c22034128a62402031aa682220c983c1622484e9e480a04927e0ce4a964d4c97050628025f4f0c005646998e0c700089e01ad260f009d13f61a65b307734dc27930470e201815293001dd80983b824b0e00b41a5a9a3c16387c3b1024019b0bc93034e203054a6261ae131d0503676908882210c5f848a706057a10716f62ba90f69c3806d2bf61ba1c1c23349288b907002dc41100c080d03120c02111ffef028f0e37d90e)))) (b 1085 (b 1021 (b 989 (p 957 32 0x2ade186588c790441e51231d58d96120e0000656a61b121df70833fa0e179c640a0524fcc79f10d5b0a11fca1f15017f83238b1fe7c140f7477040e5c1e84480587fc8740ee04be07f2239674960af072714d31e2caa10c1220f00e65000170e71cdc0d866048873d66c0238c001840500c45d339df5d999020974674f3080158003ae0f008ac481800a002d91b213038e2e440706c0552089816014a2711a7a383087f20a74080028520aea48f00ac538501d614000b40e9c83e92538f3014128d302c0f20b501ea884c1dcb039f4b0f27174d1e01223c7ee0668aaf003c6ac9a6b822458fd800fbd4c5039392638a2e68103000170ef4c29003c1c93dc3aac7df812e286df257f22941220cd85ce1028e7a38308441ee9ee) (p 989 32 0x102065c80c2305c8141f5a002e4d2624343a073223367424341205618cffa21303fffd24530f1c91016143b0b913f94c29d460df040e30e05f520b70c960d7cf130580d01087ac2d34772e14880a411d5b880e0f7242a00774e3402af616823c38ef44380c2e0440017c0220885d2f10e39e1d49908775582bb522de87759c1906d93f0903f074b69f42b82cad916e98580894b74b2e8b009328eb889fb20333b0447e5b020c58f0a8e20920651041eac3dd3dd0d22143260c835474f86839381cf8c069304a4910085066d5925e24486d06c5099273828870c2b5aa95b9c32ca0e9893fa0c52a70a0116af3840a3e10f1037d16e)) (b 1053 (p 1021 32 0xfb060d88062598fb0a0977aa423c4c1605cd83208e7a9d268911d51d0444090db944050be68304e2e68503f622e4a00b934770de81e2438054ed065f9345816982e3c5a6138aa71c222674320e01104c13a06620749a2c0a857f5911a5315c36617ca1824698ee6d08306e2819156afe406a6a62b927fe8e59720002cd21c5f1a10a0707a147a1120313942854a8ed872e0d7cb9a6bb140c8228674431142008fa984806979428047610090c3c2220781202c2a784440d0) (p 1053 32 0x132e045100a81a199dfa0a01cc8320d6103b8702859b832906804c0f05f684cc37548302a19fc08c0d0598f01d10122dc91cd2bb1ee2b829760cf05328ce182209b80d81ce2c8bbf96c0d3883248f0074edc25cf2b2d4e51324670480fc59690cfb8c4f506f4472453fd0656b4bd07091061100c06642fc0be007a1dd1fb06074bc8aca3c08888b84b87ee1439e411170875f95bd870582b6440700ceb1c88708806051c91687b120152f81fa3d8ce1033d86e3944b7b11dd42b221c36a442829c8850))) (b 1149 (b 1117 (p 1085 32 0x1d02392e044b836f06cb32ccd7ac0a4c5e494c5836fc0c8606392201c62c5227351e3e662c06052e23d02403e4589a1c06101fa3a5ad0df4438224e5c5d4d19c6b1fb0ddc80c16a24280be60506ab516b8131603b68327df51014833c34ac18f62c0683db15ea0582471fe72257cbaee1e427e65a890fbcaf1895f2d87dc3ba18fc49f9ea242e27b11c78c3301c096239038798300d38303e4df846d95c0a010a9789706e24dc21c1ee84e1a5e21c73c3c8f210e1cf16140f7467054ab61870a35bc10e4e498e) (p 1117 32 0x1cc0125e5eb86baf2594ee82d117c0e63ed061fdc0a7c8c23c6ac32cca70b29462ea58b04be89c2329903ae8f1397a3db07043431d98120bfd40e9a242e3418b1fffce6b5a187ba53b22c0e0ad820a01f10442982f2d183321200838b900913119002208a3e7e66246ff994d1eb0a951cef41c888b85394c82009e80599c912e1c9255f7e2289de5e5205c963b820617ac5e21da3402487fb0a5fa04c78e83c9f24c070082ee152a9051708f6554b71c1167faeada0201f90c0873689928d809eb44c130187c2cc070f600a253206005a5cd996e5830a24a8f2f13b8df45387b00030a242b906f6c9e1a5038f9a83a5e094a504858140c2da00d5030ed4a9c980e706958d14c580fd8001a51e5e258b265998e)) (b 1181 (p 1149 32 0x11f3b8523a1ec13a637088142a5f42601e1be8974341c7a0e471e57c8fb437d0ee0200139b687a1a170c8f41c3a4ae4e11224220185c96802cd8ed346830c01f3fa68b04a9686490e458c22983123fff32161013cf40c939c3a9740c911c10088124e60e48ee0d90297025d7e87705127d9f5c4306100e3d072b20d07fe3bd0ae87a242964c190660695a20483bfa4c0700cf94e8908e2860f058bb0a74c0f06a059812192d247a2200c05f8ca662c03028340e40c1498ff8080d58e8914e2c53ec13c37d0ee1fac2a51e5c081227f8f1b2e69ae) (b 1213 (p 1181 32 0x60057a488e0ce0479d839233ef22560c22b406923c3cc1807b4180657b4285e786ab4c448b49a3e582054cc6807643c08fc4858043e2e151d159468040c2f040d450660488824004294c95458000c552990745a8f821ee98e9a33720372c80c807268b0e01aac8e2caa8eed9645fc76714c1148f09e912050c1e839b4d161020be81a4ca63421e0d3d072b212406e1bc1f4990d38b00e308612e20ca50d99a53970eee11b320c82068b9e8397d030fdec277a05c125727f7a1202aa79eb957fe6455894c) (p 1213 16 0x7a05ce06c27c62082243c1609056c1c236a428054bdc08bbccea10e0c8c4c5c12016f0125290c7f0c77312601528fd2a496c6c489777f413bc2c9a1b877a09dbbd04e5052ecd11c101da486e092d59b9d81a48d0)))))))
private def mkDB:DB:=b 189 (p77MapMask clauses) derDB
private def thDB:DB:=(b 541 (b 349 (b 253 (b 221 (p77Rp32 5 189 32 0x5642108421084214be0108649084210842108421 0x6094f114400205f70bdf087801102000) (p77Rp32 6 221 32 0x38ea8104134920a30f6cd3429534d304104105d5d32c9289 0xc00b002ec10092291b400a0505826027b67eaba209e42f2170c003c004ae00575312e9a2026a60a09402413aa024028160902)) (b 285 (p77Rp32 6 253 32 0x7681c104a28104104924738e3ca041047c0104105a5cd70e 0x3fc00015ff8208001908c130408140a140058024304c1042fc100000104c0915001292002600a6b2951b002) (b 317 (p77Rp32 6 285 32 0x2472872070492413470410491c90772410492410490491e2 0x60a17050b0a120502701210814281240e992db0034340881408812050bfc00000a) (p77Rp32 8 317 32 0x80c0f1201080c0a1208110c01201e0c0116150f1d0f0f08080c010c0a0901a0 0x185809c01b800662602609c0036143c13c11aea0aa09ea092227823f0c04ae06240c4801820240c481898989e08f0480a04fe0c18306000010000183060c10100000000000e)))) (b 445 (b 381 (p77Rp32 5 349 32 0x5cdaa5296a0854a94ade61dac529410b2f7851e8 0x1f1266626f0bc2f0bc2f85e1121405c0037000dee0047ef800198090b8099890140501180943dc129e86261826078240c4c4) (b 413 (p77Rp32 9 381 32 0xcc8280e200d86c2007118a84e31188d4420d08828140a00d0624a71c05c14400e0281209 0x6bb3f0230010b30610610f700c01901906f02201b05107d01a0280880880530141d504700300308808806f06b02201e08b0a7629bb7ef46ce73ff3145ffe628bfc4bd3af247d3e7cbdf2d199bf1125a333797db2c3249234bed96192491ab4f3d777d248d7735d104ee14fc13c2f0bc24fc06130582c121b0984c040c1385c36370d8dc1a0f0780c0e030104c040b0b83c0e071380c06024a40c7404241414105c2424e4240ccd440cbd0804ecec04dcfc04e554e6dc641c1c050fe181851a043930e3468d164458322355800a0409db6bf64b64be18d0f43138290db2780006d9a46f400544e0b0582) (p77Rp32 10 413 32 0x6153505aa5b98c5295c529f0591fe0aa045b9b60581f03c0f03c1304c1201126048130481204818 0x5b1abbcfc06130582c78793c814224301a1c020f4390000130300c22113c83cca211088410080b82010030182129f80c260b0581062592c8783e010580000170181806060302416450c06010210405c10110400c06977f81780187783f83f88281a83e84784788183396980980b83f80a80584b80793b84b81f01f05a07985a08183383380f80f86b88e313f80e1382e0b8320c85a1384e178161b86a0183e0b8220780e3382c0b02c138201585e0a856058660380e13838a4fe0384e0b82e0a82e188661985e048a6298521b80e0f83e0381e0780e1d0b6058340d0340d0561787e158120480e03836a4fc06130582c420b0a84c26030b85c36070784c0e070380c060c19830180c018402e0b0b80c060307a53f0184c160b1e8342e130983008241206c060f078240e150a814061c1982c160b05830141502010060306a53f0184c160b0c81c02130984c08030186c060f078240e10018cc00000000026150a810080301808069757e05d802a1d583b60ed815201881fe0cd83360e681f00ff83fe109808e05583b601880aa07800164db80fe03f80fe03f839a07c01f003180c611b00f0e4fe0384e0b82e0680a0c84e138220483a0e80e0583e0080a0583e0a80e010ce0601806018088120480e03836a757e05d802a1d583b60ed822600681b60cd833606e01f017805e007801560ed80aa02a842600581144db80da03680da036808e06e008e07c01f003180c6193b9d2c9f494ebe03f02660084301831306261cc404281e9058e0b1c30f8155000a192c28680ef0216100c006808506963dbc07a00f401e8143c20d061f02aa199405280a50ae0f4fe0384e0b82e028661384e0580e0583e0080a1383e0a80e1184613818060181483817812048661a80e0384e0e293fe03e13e07e07e03e03e1522a62a60fc00606e03e07e01e01e18e0be06e00e0480481760a80a80a811a07014606206217e036036070c66dfbf5f9c3e46b59d6b3b5ffc58ded59de462ff3f0184c160b0484c260b1485c02050585c1a020503c0613028140e0d0382c161f0180c0e9686f76acef4b3bc0ec783559233f7))) (b 477 (p77Rp32 10 445 32 0x398eb00808028030081202c0b02c0b0380359c044501b6fa401024f45e130214179c0300e0e80666 0x13e02120a0a020c1a1a061e02020e08062a1a02222a2e060e0202321a8427c042414140814141c2c04241408088484e42864142c246c1c1c14a50e8743fe8b3b0ce19c33867c4fdf3f80e0084e0781e08800008020781e0781e2001201802098000007e058300f842108420380a0781e1081e07a9f3f80e0084e0781e0582e0b81c078460182e03862090240383e0c03010810040420c29578cdfe7f80f09e07c0f80f01e0a42584b0960ac1282504a0940900110e0280781f00e01c1781b09800c2885113e048090120560f82882b01a0356d6fe055c00e86b7071e0e3c1d68119046608cc16386a90d5201cc1c7803900720f0c0378067028055fc1e18186030c06180c30186011a024c30d8093011a0b1c16380df01be180de953e5fefd6b6555fd1fe053c010068f04ba0974086810d02f20bcc17981b507e40fc80588340016201602d403170262097418b8224013003f8013012e025c335c06280c5018a031417200da01120224110bd3c004020400004085850a204050414303020408a005c5000408102040858200001853b33f81470012000c333836506ca00bc01782f300a80d7c15a82b5063a0d7c1af835f00e2052c1b2806c014a066c14390b1021e035c06b80d701ae0c74035806b0aeef73cfc06130381c0603058ac26130284436071583c0e070386c4617018cc560a0502814470580c06184b97e05b003872c14e0a7025812c0961a3085842c0fa1a30d1868c03e0a7007803c20601b05f806c0620312c1840c0d006803401a009603b01d896c274d7fcbf02d801c3960a7053812c0960fb025868c21610b0d1868c24607f03f80fc03e0a7007803c20601b00d81e871610303401a00d0068034012c3460b401d80ec336d72fc0b60070e5829c14e04b02587340960d1085842c3461a30d1868c1a201900f829c01e00f081806c36a01b02584e809638b08181a00d0068034012c07603b6b42fc0a6c0054342c13d413d402dc02dc2cb4031c0d64148c148c20bc20bc20bc20bc105c05ec091c13d4048c048c1cac26641754171017542fcc08cc06b006b006b006b01754022c022c01660) (b 509 (p77Rp32 9 477 32 0xbbe1abb8fbd03b3ba89b5881818b1542873297d401138833e7312f970602c0b058180603 0x9f80c26070380c060b0484c260a068081a1b090ac1e07158340e000185c2e0a05028140a0a85418530505406030125f9bfbe050e834020d0680c0611070743a130984c521d2085c1a410a02c0a20100402010080403e1f079c41e1f028140497fff051d0d010d0d030311152b2b20131313130911294f170d4f1b0b0510101010101f1f0f0f1f1d05050543f37f7c0a1d068041a0d0180c220e0e87440130984c2609088a4821706904280b0e814201008040201f0f83c1e1f028140a953f87e7e030980c060b0582c121309868160b0582c66370d82c6e0d0680c1c0e070381c1f0f82c1e1f0180c06030ba5199cff01e13c0f81f01e03c1782709e13c1981b0560ac1785702e07c2b83701607c1583f01e1100500a0140281981b03603c0782f5a7f80f09e07c0f80f01e0bc1384f09e0cc0282b0560ac1785702e07c2b8370160ac1f80f0b40280500a0140cc0280501203c078455b3c0c4c18242404042c346c6c28303030283c780014247844080c00141414142828280c0c48450fcdfdf028741a01068340603088383a1d0784c26130885442070688428030282010080403c1e0f028143a1a4bd9ea69e8ff37f7c0a1d068041a0d0180c220e0e8741e130984c22290085c1a010602c0a1f0f83c4221078040a050e88d2fcdfdf028741a01068340603088383a1d0784c2613088040e0d00808061507814460f0884422050287528bf3f0500c260b0381c0603058242613048341a0d0586c0e0d068ec2401018542a090a80c061b0ba5c153f0184c0e070180c16090984c180a068081a330906c0e0d068ec2a02018542a0c0a80c3494fc06130381c0603058242613060281a02068cc240503808040f05000060c050281403018692bde0480505e0340680380702609c1380106c0c41581a016068028050540880c0b30680540a81500e01d6e7afcfc062b0981c0e030182c12130985c661b0003c0e070386c2403030182e150a8180c030185d2ff011f090903030101050409090b0606060f0d0307030303010b0a0a0501011242a7cf8084848181808082048482038c81838181818086808205050280808921f227cff80f84484f81f81f80f80f82204484481182f00506183683000181f80080080f81381081181b01b01b02a00a00a011b13f0184c0e070180c1c1d0e85c161d1a8dc02110981c22120480c222b0186412170580c06174bbe7e030e84c0e070180c1c080e8742e141494c0213038241203088ac06030485c16030185d29233f7d8e77e1ac35dff) (p77Rp32 10 509 32 0x4918c4981b52941794340b9ac54d45671789ad6c7c5c85e16e551875b8136e5ae7e17a04d4b6b585 0x234fff9f01090907051705040909030319071507060f0707010301070f0303070101010342afaff1f024550c4150741d074180c4310280a0b02c0b0810fc1516c150880700c03024130340910807028010f8090243352befe7c045424141414141024240010282400006424144c1418040c043800380c0c0404150a6f526f5fbfcfc062b0982c160b058242613040542a2b0902c4e0b0680006030e80402070387410080180c10957eff3f018ac260b0582c0a0f0284c2601050542a331384c0003018283a010381c3a080400c06124bb7c7f93f80387681382380b80b80580a01181481480a80a80580580580580283284082003981c81c80380380d80080d83980a80780780d803803812b12be2c63beac7ff9ff3ba8b2fda9f8feefc0585307608c118230460741d83b0220d41a82d00e01c0189b0a60a40580b0100200400806a0441182306a02c05823064b5feff3f018bc260b0582c16090984c00080b058661b0680c0602010080411000180c110402006030a8192abfcfc06130582c160b0484c26040502846331406c1a230100c06070100804020881024120880c0697ff77e7f80f09e2ec0f82f05e0bc1685b0b605c478230be16c298270a60f40988f01e02c0600c0180300b83306603c0780f014b4fe0384e0781e0380e0b8261384e0082a0a86e0b83e088560581e158360286e0080e0601405014050020a82a0380ea67ff33f8147002e0cfc333837706ee0e3c1098427084e1a0c41410d7022e10702fb812f0bee0bec04b84030402021c0be817d02fa05f40be82a3080614140a882a3034806900dd00e701ce22b1eff3f0380c260f0182c160b0484c2606030182a1b1383c4e0d038540605028241209048540a0b050540003018092afe6ffdfe05e1de0de05611e11e11e0ee1de1de16e06e0ce0ce0ce11e29e41e17e41e14e0be11605e11c11c11c11c26e16e13626e06e06e05e05e0c6190c7ff77e7f80f17613c0f82f05e0bc1685b0b6218118c30de2ec1f8bb07a07c1980f0160981302604c098338670be0cc3382304603c0780f106b77e058760b82e05816058520f8a629806299b61782e6d8aa0b8161308e0b84c1304c130ce21896218663384605816a5fc0e270785c2e170d8dc6e190c8dc326b0187c2e6b1183c5e0d038582c160b05856151f85416151582c160703a5fb7cf8086848082828282048484040686838a83828a8301858080828282828284810101020481010080a1fcdfdf028343a01068340603088383a1d0604c2627268a412410b83482140589c0a030804020100807c3e030787c0a054a7e030981c0e030182c121309824140a0d82c36081583c0e2b0681c360001800140a0502814150a80014150180d2ffcaf301cff9fc0709c1f05c1705c1309c270a4040741d074170dc0415c1f07c5f06c0f008070a81705c1705c170ac2b044150ac0401c070954f02e7f01c2703c0f01c0705c1309c270bc0205415054170dc0215c1f03c5706c0f008070c81505415054150ac2b064150ac0201c2553f00b17f9ff05701f09f02f04b04b01301305f04f09f09f0b606306306305f0df15f07f05716b06f03f01701f05a05a05a05a05a0af0af05b0af01f0970bf63814fe1f9f80c26030182c160b0484c260b0582c66031b83c163706834061a010681c0e070381c1f0f82cbe0f0f80d2ffcaf73faf9f0109150105050b050409090d011507051506030111051105050505050f0f0b41070f0701014280e5fcfe0384e0b81e0780e0b8261384e0d8360d83e1b8960981e25836048060384c1302409024090240f83e099060783e0380e0429703c7e7e030988c0e070182c12130984c26130d86c560f038ac1a070380c1c0e05028140a0503c1e031781c1e03018212))))) (b 701 (b 605 (b 573 (p77Rp32 9 541 32 0x8042b75ba576b541e9a57867a88f41e1105250aea62418098602b1b0d06db8180ac6c36 0x1ada7ada7f7c148030fa14c2986d0da544388380e21c4648c902a0546c88f14a148148290121fc648690a60640c8c95bef8290061f4298530da1b4368710701c4388c91920540a8d914a148148290121fc648690a60640c88f192b73c9e00020700402050080a0b058140a09048244217058181a03030040006068400a0308040000000a5f7f053803c3ee14f0a786dc36e18b071871c38e1d5121862c31618b01d807403a36714b852c14e0271e787843aa00e02304d40da08b033819c5ced7df82980387d85385386d86d86283887187187509086286286280e8070070d98a58528298098f387807501504d01b01b0198198b9b1991bc59de7f3e020a12020a0a060a08121206060e0e0e0e32021e0a020c0e02021e06060e1e0202020686852eb9ff178660d80e06836068360d80e0584210842018062980e1f80e068241685a0381a058620180c13a9c65642fc6cade07c3f8be034408450420a4148290441142280c0101182304600600c5a8211060841800d03a0342786401806c0e860006034068635b7ffe7c046c241c14143404200c24240c3c3c3c6454281c1c043c043c0c0c5c0404644d0d7dfcf808a848282828103810484800504040c89848081818087000700808684a1c7bfcf8088848182818282048484848488868683018081808080848084808084a1fdfe7c043c240c14140414102424242424443434180c0c0404240404240404250cffdd8ee7f49d47597e98bb4bbd97dfeffdf028bc3a0b088440a11070743a05028743a150381c064d0e82c6a0b0a01416051481452050285d29b27f6937b1f0957e357bf4f977946e55f8ff78d5efc8bb28bea3e3ab6c6ab228af3f3fc63ab6cafaac8a18eadb2beea783f3be0145481d0020440884901c0740e81f07e07c0f8a905200415817002050058010180140e01902c0580780203e0140281d024b5bce29ad1ed9f91763fd5e7c756d8cfcff95f1d5b633f3fe57) (p77Rp32 10 573 32 0x6241708d1d4399e051cd05c1c61c140800c01c0308a360401a068f64850300808069b36181004010 0x9f7787eef80a2e83a0080a028160585c0703a0e80e2e8160280a2780a0280e0380e0380e03806018160780e0280a0e80ea7ad65fb3d6f86af1f02844160b08844000a060643201048242601018541413028141e01048140603018052bf03010b07070707050904090905050a0a09190d060903010a050a05050101030b4257c0c400c25418c18c21421419421411022422425c25c10c14c10c08431c32408431418831c03425c03c03c25c0540640640c58fe3fbfbf829c01e1f70a7853c36e1b70e3838c38e1c70ea89483521a90c5807403a00e1b3829c52e14b01387fc3aa0550a981f00f80670338b9c79ed59e357f79169ffbe0a40187d0a614c3686d02a1e0389630e21c45982b0560ac6c82904a0480481f03e07c0f8b30a629c098190322945fada126f2e3c62bf3cf1ffba5463ff627ef3e05880062c486f210084020f28244122848a1db074a01086101730610486832a1298086057808601080ae0128020008002000800201d2830c0c3002006a80d20348d5ce75cbe2dd72f8b75cbd7814f808a84828285010201848485890c81808089010105830302808081a135f02cfc062b0982c160b0004426130b8806610048102203018800a050b82010100180d2fbfcf808184818282828184048485858c818683018080848485820202808085a1d9e320a378df042800c53a10f0be85f410213c0b089e44f224112081f40fa07d0ca81844123d310e8f4c5f00510cc890423609d02180f407a2bf6a57c0c400c3e418c2142142141d82143b43b43c43c40640642940842bc5bc3145bc4680b403425c3c41f418c0640643c58d6d3d6d3d6d3)) (b 637 (p77Rp32 9 605 32 0xa030180e04050401f01cb81c0201435f0f90803036130a04e720eb0d97115e055282563 0x4d3bbf28f28e67fff3cbbf6e4f32bf4d8c8feecf808481818080828285828888889186838181818085808084810101010885888280808f96213f3fff7f9f01070903050505050b052b0703030515150d0105110b0a0a151701010303439f0109030301020523230b03030101030b0b09051301090502050b01010542cf8084818180808102811191848181808080858584828090848285808082a146bf4aff7315fed992daab5f233ffeffffe0781e0781e1f81e1785e008060180810006178020080e0d8360981a288361d01405086a4e675038567e030981c0e030182c162b0984c2e0201060661b0383c0e0703834060a05028140a0a85418150183d29f80c26070380c060b058ac26130b828040d068cc36120781c0e0701828140a050282a15060282a000180c34957df8161d82e0b81605846119061d876340260987e4d8a60b85e0b82e0b80e058401004010040158560d856158160585ea68ffdf8161d806118460a83a1d8760c85c0a05c1d8360e81e0d8380381a0f8560584c1301806018058161729d7cfc06130381c0603058242613060281433058340e020106c0e0f0500c0c0606028140a0301806030625929fef1ff7c0a0d0e8042211088743a1d06030181b1482c0a1b0281408070381c0e040101c10080583c0405028052) (b 669 (p77Rp32 9 637 32 0x10bc2e080c46a0f6d03399fd500f84186e78108c3c040606a0d101188014030180c140b 0x7c4f0dd79b55ffa17bd9fafd4fde154586c081f45888484545a2c83491d08930222e8bc5e300dac0226b4c1042ec80ba570180c097f0184c16050582c0a030581406090480c1e070984406050b8081a034b1d9f0220002c831024020128250040340c01105a0440686301601402811088028068630921100580203a110012dfcf808482828000008282808080828381818080838180848380858380a13e0200120202040c1a1a08080842220210100632080836060a1a0c1a020210845f01a01c228090120441e0790f21e40081710a01c0b84e00623c4788f0460c44781b03623c0881102ab7d63eb9bde559e00004000008300040010000083060c0830004180040409ddf028143a05028001819008000a05058043a1d0081416030e81c26094bbe05038740201020241209098340c010284c361b04804220f0d80c2e01008152a23d7af2fe91989bfcb1fafc6af3e02120a0a103c2a2222162e564e0e0a5602062a1a02222a0e162e2e02021e2e85e7e030982c18260909c4e14010b048011600c00770300c3203098503c1e0f00c069539852ff3b56323fbcbfff2beb9) (p77Rp32 9 669 32 0x705c1602070200408774e034221409c171d0106c274687068450a87078081b79409f403 0x118df92333aafe5af67f1cf80848282818004848489828102808180858582808385838381808084a1bf7e058021d8360582e0b806088181b8160281201816148261b83604812078160280a0102a01a995f18be772ca2afa7baca677f45de94cefeabf7c0a1d0884418190c81402040a8285213048240a050283452050284c160a0780c060f4ba3f56ef442cfbf02c000ec1f07c1108c2308033014190081f05014184230881e0b82e10040084210502701c0705149f0109050511011f1f172f051f0f1d0d01030103034305151f030e121d01010b1143d69fdfdd78eac7ee7c0424141410242434182c0c042c24040c2c041c14240c242c2414043404042d09f01090505050409090d060503010b090103050107050903090b0905010d01010b435ba35dfff07753773e02120a0a0812120e061a0c160e06060206020a060e0e0606060202028585cf8084828282048485858683058180808081838085808181818181808080a173e02120a0a0a0c1a1a161622100a160a0a020602120a060616060602020287)))) (b 797 (b 733 (p77Rp32 9 701 32 0xa768101304060361c0c0d3fc238300814030c3d8240a0e0884c12bc50424061309c4427 0x1275377bf025800c2f60d306981941960cb032800000000002589bc74626f04c8fbc3ee0520d2003c19a0530669c4c0523ef03380a4052000011808c2a6d4dff49b9b916df7ba6526f33c7b6733ca37fc6bec7fbc7f71cf80e2002847209e827a04c0262098803803d81ee03d80f60fe825a17d825a07304e609d80e200b8104041077a00182f213b813e01e81fa03d806a01a817ee7783923379f010905050a0509090d0b070d0b0c0311130f0107130739151327071301011943c9fef1ffbcf808482828e8717a0a0859386839386018a968f808a8e9b8b8b8b858080a18d4bdf7269ceb7d9d194dffe68b4666f8d4bcfe0384e0b82e0e80a0684e138420306e238160f88e0e81e0d81a0380c3380c0300c03036108561580c0b80e0381ea4fc06130582c2a030684c26170306c1a051f84c1e3f0a81c0633030180c060b8542a060c80c06064bfabfbf3105a3337b2bdc7df7fd9f1b4fff15a5a3337) (b 765 (p77Rp32 9 733 32 0xd038462309042290b038414b74920129c0c060403d007d03c30171006804108f02c351e 0xd7a66ff273fa0c6563f5f18cac7f0277a357ef8143a110883012190c8282a0a008ac1201000440a05088140a15078640603078552ef8143a110884412231182814011582c0a3d028241e3d0283c2a0f0780c060505258f68de5310a4a5591290c5e3698a9584610946908c21095637e578158f8120a8620683a0e8480880c1886212858161021b8361582a0a812098120f0561281006012048481e29fe7e030784c160b0582426130285466020d83446060180c2e05068140e0a0880006030625f20303cfc06130582c121309814243300080360d058241e0f0182c06040207c24090904804000180c44949be97db59fabc77a785cf80848282820484848d8186830581858380818080848184828086808080a160602177e02120a0a0812120616361a0c1606020602060606060e020202068585fd945ffefc63f66346bbfab82aff247f3e02120a0a081212045e5e5e5e2e0e4a1a0c9a0e0e6e02024c4d6a9a4e46065e02021e851bdfc8cce7c04241414102424286c3434341c34180c948c4444042020f4942c1c8c4c0c0c0404250) (p77Rp32 9 765 32 0x155000e0b15860311e0586c261c0783e6e040503010078308a68f4a55166410994503824 0x77abd6c6aef74bf0160001282502a0541281f03e0340501f03e0b81b80503e008010030860440882700e01c112d7eb1df323df49bf9ba357b1a3579f0109050519333306051f3707371b0315020d010933290d100617060b0b0d0601011142a3d3fa333e5af7646472f726e84dfe7f0141304c09024130441104c0404c1d0740902c01034060540500c010140f0240900c030254be161566eaf781070404098989818002800080800401010403028282098201010181808081a18ab91aefde7e030982c6e1b1b8dc86211481cde0f008fc3e000b81806bf1b88c3609048a4280d1480c0694f0010102181868d1e1c481320c7870400080122550d101808108084800074fc06130582c12090984c2a0d0680486130986c16130b80c060d098346e1d0a81c1c0e0683406030aa5e23ef814021d0882c3e0c0386432070186c022506814041b0281406030180c0e070780c02030180d2efc0b0ec2308c0c0301f0e4390180800c240640700c0b0140b0200600c08020080200701c0f52142fbf02c3b08c230641f0cc330602002c6700c0502c4b11c130245702c1400c0b01c0b02c0701d4ef8143a1108864321902818042d008943a03008740a030781404000100804020180d2b336fdfb5a59259f))) (b 829 (p77Rp32 8 797 32 0x110901292909010109090909090d0a2684380d110a0a091d1d280f0f130e0a01 0x13504c13e000000015f00000000ae11c2e170b0582e02705fa2023a047f0600081020c083000408102000010277c2008421080257b0a1e89c170582ff000057f80002a492780c91a06240c49e609f82784) (b 861 (p77Rp32 6 829 32 0x3a6854041a5d41d7dd4ca20f30f3cc05e2c930a30c4d124e 0x800bf44074048fe000004412421f00000000aab801027b21554ce112a8e800255340412a54260989000a00a00140028027f800011e0a850056150140154a84a94250b004) (p77Rp32 7 861 24 0x509ce9b1fa29b060ad1a33a6881020645982c60c22 0x1aaa2acaa890b2c02481a6e0e8095bf51120017d00fdfbf7effd8001f1ffb0077ff7f3efbf60c0fef604eedb2400032c6fd5f47300444a7b81800a094d0300f129a18078257403c13f00f04800280028282806802482ff0504fc141342411340641328594484))))))
private def hot:DB:=p77PickHot 11 6 0 64 0x660428a98d4114c80550a312222ca38a92aa5259415a1b82f85409c12f285d916313a534498801b2340573b31304085314211a50041887112458648af13e5444aba112023c6895412c3544345211034c6608185a249fe0ca
private def rpDB:DB:=(b 1045 (b 949 (b 917 (p77Rp32 9 885 32 0xb0b1308e0f4b87e3b6886cc0231ccec3e2a54149708b1e1e89a1f183f8aa572c86c5439 0x362702da316c62005d2b677eb90db03965efb1f977b456898088390faa8d17e42e0d12ac603810b50fbbf8f8e3f2b00583f50b70914b50964b9f329415f242541f1d25290e9ab401117fa63cde5c731ab9533bbd04f07a59f54dcdf802da3662d002f9576386a82b9d92f3e2a88f7d99d19c2cf245662d002f9576507717266ae224142a36c77f1ca32036713dde38ab8600e68759eb2802b293c5acf59786d59007b8595949fc1da223266a2c84a8925c24c7fc317b98cae764bcf7f9423a5d52ebf53403e0ed685aae004ca7259971ff9adab9615fa50518a664aab05c00591a97534018f7dc14ce942290c8637abddba55f147ee39cde07c04c79c1a82006144b1da479e68fbb74abe2908090c6f5794d87679d973ee5803c350642544b1751a52f22937245d52e97d573895d5356b01bbc8a8e01f07f55dab60070bf55dab75ce2519ddfb37aa79389b4a0a314cb0f79e43448ce8c2ccbc00eddadc56564e1d6f1970c06ef23627378d6901bbc60edda4eca3770c06ef63ff876ed26b123215ad0b554009183c01bd2da286) (p77Rp32 9 917 32 0x2c06c30913e26586ad8b1ac55652f1cc2eaf129be6616d219d4cc471108586130a51003e 0x3a78815d87274dd46890e2a2b2b21679d8149db2b6ac7d8bb1a0040ad5fb21a1c48e1e46cd9ef407067599c5a0040a95302423a735b48b5fe10eb160401695d670208159dcf2363a8c229a2cb802d290722f1399dfa78815a8d0e24802385e8ebeacf5c57cabb32256527d5969d5ee680dde7872347777beacf5c57c909506644aca4fab200f70b69d5faaf23102ba591d28307105ea6e553dda81f56101bbc7042b293cba8a0066fb13eb576a787297889f975184474a68b165c016948391789ccefd3c40a5f242541ea64b9cd0e243082a008e3a5d1eafe036a8e9db5cad9492457d8870f80e9b40a7ec86871208e0e9b780592e79eed007475f21397a0e93d15449095064871054bc50030b099dd92e720a60e74801813a2f2f2f29a6fe1ca4b1f413168653eab750b117a6cef3dda0064b9d7c84e5e839fab3512425419220afe95b05de9edd1a56527dab12bfd319414633eda149dafa360a8593abfc2b1604b4aeb9e66b731e43072a61e48ed9dc80cba9b51a241075bc9f84cd6d1950ccbe7a00b0e2e314cecf5329a311e1b68cf040163438967309ced3c5c394a1f653466a9cfd90d124dcaca5ccf886f5e1802c396c92639ab9f5403269337482e4737e2fccd6cf86d18b72f1850a2f31635a4a5d68030e9fc694a0d41f204e3af76285db469a782e002c5e452678ecddfa216a1c9b842675e432678ece493526e42d43b49da0396b83b25cf41da005f3c954490950649c1053768ced623c100587)) (b 981 (p77Rp32 9 949 32 0x3e2acbd5b2815cda1724a4f30ac39987085fc8960c62a86198e2437e9369a425a64c5550 0x9cd17d3a1fb18d400814da35236a58eecde767b054ca85dbd80c8689302f6bbd2d02de0727b3802c87726a34389302f65f9d4aad75b3aef4341beb027be7ce7ed03e6e06e3c9a8d1209a77c37700205368c58e0f991de5d0fe24cf27e752a9cfce5400814b89b90d9cb70a018043438915cb9f550b0013db5a3773ca9810c807b05ccb596b60040a2d388cddba9cfd90d126ee0040a4cda3163823ac256e4016ddc2f948f8f262056ad9e34abad53168653eab750b117f8fcefd37bcb2ee2b9d02f909dbd44909507d2fac9a1c4882d56db4ea165bb7d6b654c0967c05285e44b79a1c4b6296ddc2a165bb014823e52256c96c36db69542cb460040a843bae97fbecdf725b55d6cd85b17de2f51a256bc04a99df7bda479db0542c33a3ba89c43e2050485e3c4e8ee69b3bf4def2806596ded38050b0b684343bc122ee4375e6d0a79c8507339c380e0d819db8b127cb40800d0e253b60f8750b3c2a1f102a1227d1e04e247e5dcd3677e9bde505961c0209db4cd0e256b42956b42c95008276d3343897832eced7b00384ecdbd18dbf5ddfe830b3a00777def73b60a858674ad92ea287c40a090b47734c81edb7215b248c535790086c74e2f8500b90db0397a07b1f90856c919616c1cf968010041f14e27e9e8113e8e563b4a1f2af8555009533f640903bbf75e522056a343893b27c06e3c86871209b09984b8e714f65b770a8598bc04a9993d39ba5c6ba7640ed3dcfa7f29102b53054c790d0e245a575a009262b002054a9812c11d50d00cb808152a62ff4c790d0e24e1719695d661c22b64783a5c6bff15ca99d3f3bd81002056a60b63b5a632d290721a1cbc7b1b25cebe507598148f04eda605449095064882f4bafadf2310284afb6a4af0e53e3a8cf969d7faeec150b113e8e53abf80102b3bf692d290721a24bc42763410291e843a6) (b 1013 (p77Rp32 9 981 32 0x110d57889640ddb83e7b5814878c3335a46c0d8c682d65a8aaa5775d88d141c631d14d19 0xd385eed0ea180ddfbec70bd37908814ac7e49cfc3f6559fd7512425419220bf8fa5a5f1d92e75f210c0fd7512425419220bd2cdfbac91f96948390d125facec7141c48c53639540040afbe596cbc071b102870d734d67bf24d1271ec3dfd078da35236ad0401629ebc77db102982b3a3b4b5401e16b03e7600e74d7482e427f4463f55ee24cb1790eef08be777c29620516512487379dab30073a6ba417213fa231faaf712658bc8777845f242541fd3f93bbe14bfaa20516eb2474a0c1c417a5cb73b2fa2119680fa7f24608144254196eb3d2c82a38cc0701029e368c59c145452524a1deab893885de368d09c5a53ea1614545363e79575abca7a7ea3438918b5ee10a49419a117b2d002051095065bac905e975faed7d0fd02969ea8078da3163d73be69ccefd3f51a1c4863862d3d77aae1d0bbcf965a5758460d040262839449218da31684e18b9b0e4344a81472203e48c4c38da648c85c9f87c510285e0e92fb7716b9b1b0da25efe1b710073f64342054a9813d5fbd6d1a91b52c4bd7a1fc49877b1f5b279fd02e3dbd8060bbe0881503df9cfd90ad9243f8a82314c38bdb19ce83b4da5f36b6ca00e7e43f89321dc9a8ad92605ed486de03b0a1603ece3d734d60d04a68d81b8c25a7aba95db870073f64344840a42feafddb68c5a17af43f8930ef62e27e6d534f3a956035df42df5879bf732a613df6fed4e7ef57b8f26a3448269f6ee0040a6d18b1c1f3287f126f6230755aeb9b54d356a95de85c58039fb21a242053027bedcb0e5bb1fdcfe1f074940645c86d81cb086877b3f3fa7c91fa07cd85e5db99cfd90d0e2487f14a9811a480102b48fab4cda316b0c7ada1f9968a0132a172ea205169c64eae94ae77b2687cabe15540254c082051634389273b6cae436c0e584293a3cf8815a07b1f979e1b462d60f2fa939fb21a1c4b1262f7e8e1) (p77Rp32 9 1013 32 0x4a61096833c5879e515276ce15bb92897ddadc169c1825ace64ce9483aef6a137c8cb055 0xa66486dd6022099b1df08270503ee1cbe04ce80bce5aae5246fb98fcabd97dcc44d46f76294c12c11bf49e245329c170017eb278b191c97097dfa90c7a0a07dcbe04e4befd4863d04a9e01f11f2a4fa53d24382100266c76086397843666c76c16005b410c1c913513772f2ea098bea7ef2f92bba468937da8c9c74d7f12b97c971f2e56ef76d4ed6800108ec0e8ed90064099278acc0bc5f2a5a9f921c0d979a919779cf0cee46e5fbe8f52d8396436b9a2d840396fc0c95cbe4956b27b8fa76b4000858c8e4b84b9600c81324f159817b3068016d0431cbdfa4f1145969b8395cbe4b8c8c798bb8fa76b4000a04c91fc1cc5e054b7d8585054030a2cb4c908eb7a93b95cbe48e26719d7e93c48a65382e1829c2372fdf4c9ee3e2c6472cda2c21fe4765c29dad0002813b6e4b79c972a8010f8268b8072ad2ec8ea64687123ca22a99c45c598c824070745c65d32a602f05fe4c6572f922d25d630f0228061411d805092406d850518505843fc8ec93e01cb7d42c64f273645d2e88dcb8603d3d5a002b97c9048024211d8058148f404c05cb9764bc170107fb0daa1bf012a614171671082c28dc96e97782e3069f50541392e550021f66d0ff23b0430a29725ba5de0b8c1a7d4159543fc9c4bd6725cbb99829318c4ff5400178288093e00b7c0396fb39b22e92b97c950b050599dca45a4bace048423b00b7ee514b28d25392e487d9b6c2828c802de32300e5bec9782e322e950b193c58c65c3fd86554a9853f0b0a7ab400572f92090048423b00b6c43542da882001784030a158e9fa8d12779645d2e9aff65f257639ffd3d5a002b97c9090060902f6e400b6b70a858f8a47c3c9ead8f1a4c6572f92f1eff681ffdd049cdd1718b49759c2f92bb801183677645d210d0e2537d6aed4ffb40f21227d1cbaeb25d2be55d8e9d200604528325caa5bf9cd18a605029751d1b0542c9d5fe158b0200b4aeb38be55d8eceec97484ffa604f47dcffdb05ec7029157be3d3560ca987bb58ce9ebe55dea64ba4d0e253d5a00573f2420241059174b8f532343892ff4c65a5759873ddc574cf568015cfc9e53c010467caf27e1f5f91ff71029449095064882f4b3aaf8057ff0a5ff5df6a2484a83247249a8e20a4dff48815d2fb7f95fcabc7ecb56f7b93beee1eca3200e74d563f277eef9fe7fc721a48bf7ccefe7faffa440ae97dbd44909506487105f2bf966fde20574bd4c9739a1c7beba89212a0c9105f2a8d1bad3b2e180ddec77f7291dfa4ba44d78fd7a2d721bfdac2bbd6da32037792d9bd53cab9f9273a6941463f9d32c31dfa783ddb63dc100b90dbe343891575ff3da100a44d6c24389)))) (b 1141 (b 1077 (p77Rp32 10 1045 32 0x63da714d491b4645a4524a4657f84d09462610e453857418e00c03026c902661d254514817823873 0x1ad4f9d08595cfa6195816bc413d8513cdb479e633368c32c193a63255582e42e8ab9ab80f8317bba0a286229149045840aab5a9f3a10b2b9f4c32b013d7b72d7890c70a279b68f3cc666d186583274c64aab05c85d15735701f062f7741450c45229208b0815641f65704d4f5af065c309b75035a9eb5e13d7b740f2db5d0c2816caec0b5e20e0c28e23cdb479ea8c0601981368c320521b52d1c196573ef30011240dda17e002335a9f9b2b9fa96da248181622ba50ff8317d089f4722114490328592a617f9318c0846ef2e323f1692410fd353540013e988cb90f01028b0c3cd8fa6f9307709307f0b23d0474cfe15c8964137b90958be4e264b329c170017efa050aa2824629a12e0f6124b41d8e77718c90f9aa802df052dc24115c0a92d21b57b737fec71ab8e4e54c60d9fe1b4669f85311d167297273745dac8ba4e7ec457a572f921213c60e242cb60c9d560b808041ec26a684b2d077093aea2ab05c0400b0b2ce2745005a709f1c6060eca35917484250924faba8d123890073f15cbe490bbc6d18b427168a7d42c227d1cac3e7e24d09707af8ec8ba4be4aec70418183b11d29093574f6772bdd4c88fc3f4d12f467e23a50c95560b8020f4b41dc248e04c65c3fd9ad954c14e0ab9abfc18bdc632ceee9b08a44b209be11f81a9aaf508707a08e840446d18b41dc3cfaa64bc17000264f163272e1fecd66aff062f718c90f9aab25e0b873ea85048c71023a10111b462ccaa99bee4e6a34499dd91749d890bc208e4d3c17010418742022368c5a0ed98e9e1802de05e4fc20f60ec4f023a786e665420861d08088da31683b1c28423779c4f52b97c94f1680012008e5e28441c9f4cc90dbac04413363b83504e3f06ee1cbe04ced8b8e63bf949cc57e1469265f70f1352ad19b259f50365e703223afe27860cec1992299995cbe4b438d6894b8e921a9ab482d64bc1720a40447298356ef05056e5f0279418ba6937c19b482d64bc1701414c15f08133b86fa04e22ab200f3f4918eade8c7ae1ec51938ddeedaa82d0037d8c11d8192f382f63b27f900870cec15b97c09b749fbdca4af751a24eda31bd49e4ae5f258ec9fe41c64d1896ff2af6536431c91374ccee62e084d470cec15b97c09c721a998088266c76e1bac9be431e8272f0877e77551cfd2e46eda23a51cbe04ca) (b 1109 (p77Rp32 10 1077 32 0x2546c2717a71d697f08610a1e160991f83143d8d94417374e95084769d01520e935a4818c337a8f7 0x2f780129209259e04228920650b254c0808823d3b408003f62651240c09cbc819fa75274ed22851240c08e840446d18b451c45a3f26ea728dfb2fb9c89a8de8e0f87372a1353f4e2ee6ac92618dd57089dad7861d0c46d18e95a4508044903022d1173cf539e439bb8bd6bc3ee9b2cbee6226a89206b03cb387146f474472e23c736244e8e90dac4f9509a9fa08c6eab844e8218742022368c5a22ee8931436493112a9b63b69beca65fbe85048c53270b2fa24837a3c35af0619b98fcabdcc44d424489d180045cb1f86b5e4df1db6431c91372af191229b2cbee6226a8920dec4be22fb3a308e6ac926031cfaa04c9a266e882e413f91187ec4d950c469d08088da3445d21b52d9643133717e8e720831148e489a89bc4c991243a968100020c4584e744904f623c7de70e38f2c4aa6dd6bc324449950c468a1b2fb218e489b957b9889a8de843a189122da339a93fb24980c73ea800264d1332230fd7447b117486d4b6ba76c1298f0ce1c7ad7831339b26234fd81e32d94e30089206043ba307350892064d71bf00cbee6226a37a09f0437b3598dfb40894139f6597c39f486d48c531918c09dd9e6da3cf54611240430e840446d18b44586772ec9782e250eee90ee28a452292f2107fb35b08d0282e249a11bbcf1cc224818131caa010ba20543aa688981486d4b0b0d5aed316b5e4c73db4c96b925b65dc50dec9e2c632e1fecd633636e2c36079620d9f613779e3801772d78968f44c22481a21c13c67fecd6637f10b0ef0ba205368d102521d5c40a436a5bbb257052fda9571ecb01772d78968f4cc06019813c6a113d7028a452292517b92fc7a4f647c5edc5dcb5e25a3d3301806604f07ae73814522914928c69ea8c00790a389b462c3d64ba2ea2e73a1f61fe17440a13567bddd21dc11148a4d6bc18514a43ac5b462c69201a45e58235aa08a0bd086fb47a6611240cd42e200241360d56f1a944f4b25743dc3b8a0918b1caa00da316145229149290ebb1b3f142e881566b53f73f97b787940141b657605af109745d45ce1bed1e8980d98a0278e20626a6b26940325b3fd3fb3ff6b53f52dbecd6237e27ad438995d816bc4b47a26331404e1e12e8ba8b9868377b90937b25847356493018ca705c0401d10588145f7208943f6174b31d105994b259379a9c827f2230fd8734c64aab05c010ba205022cb40940725b3e3ad78f7dad4fad42c86140b657871605af13c0e0c36ca9811c5c9fc82c9e4cd4e7e86f141231851c479b68f3cc224819b461960c9d3192aac170042e88140a0521b52df7dacae8920604d5227a592b8aad7831808b38ba8d7435b49a05b2bc0869141231851157357f8317bba0a29148a49e6a6321181b03cb486d44f5a07b0fb96bc4b479ea8c06010ba2056604da316190cf960630adb67ba7e22f2d3280a4b67cb5af1f0b5a9fa96de2657449033005018) (p77Rp32 10 1109 32 0x38840169e96c4471088c08c81160352dc8d11457058595e4e220472900980f8ab3a86a5388456078 0xec8e282334b7632e34f774227d1c97258b47b5aa2481a54c080880c6613a2c80cc0880c1f0080ad783501196873808ad0e35a252bde417feb5ef1182ce646389312788c95cfe61525974d8e1159d968f3d5180115a5ca2057c1bb22f2114490328592a61ea5022f464538405a44944d7d1be4ee60a3236e3463657463c62b25e0b82ae5fac193e2b458c65c3fd9ad7bc00d79c10288451240ca164a981011016124fb227a2481912c0022045fb30180022032711195ede35cf22b808d56033e20506044061f7190fb20e98a1ca33b74a1d8b6a31be43f00088190fdf21ea348004407efb136d46f46d04405b6a37a36eee844fa0372953022e04406467b47b5a927a9d880c246696ec65eee808514372a0b893cf95a8f79a23c110183c64a55c47a5496e8220308fff60add4b34b500892060440615ad52d5a3d1cda9eb5e5d186c27303986802413f911bb9982a02027b11fe23062b43f4845124041942c953020c102a9ecd8a110b44cc97eb5e0cf9114b75294011188144239942ca008878663cc43822111f17ed1ed6b1763088d8191cda9eb5e0cb91dc1108b913d186443a3c89ec5cb47b5ac5db02d78882a94ec9782e1379c74d8b719f744178a7303b421150b254c08ee65f7209fc88d7861202676853c48a422d6d1e7aa30022b440a8a7449030219e7c88e89e00885d105a24818117dc827f2232084736a95c8f20880dad1295ef25921150b126c0394a2481a54c080880c4e2ac88cae5784c0010291240c0884218d0b15e4df16715a5f71624ce118ca592f05c0400bf593c58c40a2e03d40c6fc5fd00e08adafb8ab99a9c74d8af3cd5479a15784c002259115a205224808842184ce2ea1a2be20096440a2114490328592a60404790be279855500f837645e422892020ca164a98989845c59c540c6fc4a482496782020383005be2a440a08325f2d95c40a4490308c822fb904fe30d))) (b 1173 (p77Rp32 9 1141 32 0x45fa4cc9abcb1956c3914c5544b5bd8e9716b00d14f6f83cdcb849e30dc6bf45ba142c45 0x3c930024189a24819bbc10c6c938c72f207d3b539243821529f5b202f396ab218999888e489b957b2fb9889a8dec92c919c74d91719f7e93c48a40f24c009062722a20522482325961810c8a790fbfa20b90c7b04aa9203d0220f8bba64ae011247ce1be81109212cd9196878606475bb2dae8af2925d6bc3a63baba64ae0112491f2d12431337172fbf432477648d8a0b328bfc8bb979020b9062608349add96d4b492c0297b65b668eb8eab4bb4d92ad6bc892020c9f4416a575af17dfa90626a7e486004cdc5c11018192e882d4aeb5e2fb90626a7e486266e2e1971c07a044073c62971f6295ba20bad78bee4189be5d501e91240431fa4f40d899b8b9064716d1c91351370cf52d7ad7b46b44a644da41691aba20b7291bd7e93c48a40f24c009062722a205224819bbc10c7e4353301104cdc5c3081409c3759069226252413c1290d4d404471d1028111038a5b22f46431337172291c913513714f2a5449010647cbe64bf5af28780e0e8b8c8fc40af8317d089f472211449142c9530117f9318b492087ec718c3c86848a70d3712643f642e03c84542c953027868d24f85212d0b005be40e38cb5e25a3cf54600081514e8920604324bf260300047a146e8814a160b2c37b27939b2745c647eee660a4c62d24821fa8080c76fc98010a37641420ad8b2c37b27939b2745c647eee660a4c62d248320e2050a795287ee6041942c3c8080c92fa8038088061b2ec9782e07fb35afb8073564930205021750c2c28dc71ca28643eca3f7e0c5eee844fa391ea4bc20040a44908421831241ecc62e2ce211924c020d1e6c24048fc3f67cbb25e0b81fec32aa54c4c4c22e2ce31fe7a92f09800205224818110843020b0bd1fad6b1f6d5227b10ed1e9632a60460ba3e7e0c5eee844fa391ea4bc2600081489206044210c8f0aaa002ae2054a989b1042e7742f000880b191c8fdd7c872a628cedd2c85b518d97531909ed8f6e8cb49784c22490915c047a8cfb278b191cb5ab47c69c7beee80889f406e52a604602051019846b23315704405c9e2c64731aa2407da3c57477c748cfc6ea8582cb0dec9e4e6c9d17191fbb99829318b4920c72affd6bd43e0c5eee828bc8f5241b020ac933af0980c003f440acc0884219ac617cbc68be85260002204aad36d2b9ab5e0d1cf11e31384f1d711f1da84684b98056bc181101877efb05a9eb5e0cb84f621c7) (b 1205 (p77Rp32 10 1173 32 0x4f1653142c13c3307c8131d7a171934c8e7154740713154d33415118bc495483306d0250c570a852 0x4314336b568f95bc4ce32921006ee81a8146009e106a55c27b10f2cf2be5cb02a113e8e449e2b30f7df228a2ebc25d175282e6f6e8b602a10961ddd01113e80dca57542c1779656b568f95b61899c652423824f97bef90ddedd15658d0d406ee844fa0372a051802a841c127ad01f60852a0bd91a68215800440a54269da052a04b036c32138380fb257ae4b1cd4013c20e093c214a87d0f004de2c6c9f28e2057c18bddd254489f406e540a5404116d4a27b10e8ead1ed6ab91f4b7653636655440addd254435028c0b9603c055083824f159953671949098a51c89f4729f01b0280399ab5e0d40a542f2e46a1fecd6c2aabe0c59e90714f2a5cca16044a179f8e17190fb2489c17004a38815bba4a8913e80dca8140550838842c36c8730cae1921405004f084094f67194908442e882c40a211cc52a28585f7209fc88c3f651e143a944f621d2057241b5aca6e2a0c0b9652c13c20e05bc5148a4524a545fe44d44f0198a027950815f226a2796ea3fd00198a02795081b308b88501846930bbc61501f06ec8bc84732858989845c59c5875512c881540a548af0fd945e0124560f2f98a7952a8780665935187141102be0c5f4145e44239942ca052a022ff26366f171663209e012444347d2f980e029e54a892285808bfc98cf123a02124e18b8c8fc5a49043f62b645461e4fc40a9417f761fa756608451240d43c27fa64fd6810f123c938c501540142c04808bdcbc83bbb0fd3ab3042289206a1e13fd327eb4087891e49c6280aa00a160240424f48be4a5e97a91b0e2c1a7d65c87fe0c5f4227d1c99dd23cc061bf71e24ef11099568b3ca9811dced485b2e939ba329c1701407c9bc9cc00031b266c88fe4c64ac6494d23c48e808493f3244c06000bc2021389ce31baa162fc980c0011e842caee6cd326acba4e6ea4bc63487f1499b223f93192b247404249c6049298ab5e0ccea2ce2eb44a4291e606fe41cc1455d7c403a6b3ba6ddd089f472044bf5af069530228590291e7603d40c6fc5fc70456d7dcc0092b902ae60a71d364bc6264b62bc63410ba869298148f123a02124efcc22e2ce265382e02001098b326f2fb0f1b1564461fa5721249c7) (p77Rp32 10 1205 24 0x16a854584a0fd7924877241057c0e4aae3d14d532c8cc105600f4bb27cdd 0x344ef000aa2008e5e4265cabb9eccc89228c2a61aa5c9823e25af12d249ccab94fe9c83a61e42937b0b2e2d291782e338ca48090714f2a5a103e0c5f40428a1b9108e6295142c98f9519471028f4c0927a02011c4c18b7cc2cc3885fc975fd883e732627b3223d739074c06014013c4041c49bda68d17b989211cc52a0acbba9570a29148a494a83f66b31bf29519fc6c4b61074c2093798d74d6776491382e107169a345ee62588fe0c5a50b38ca48401bba113e80dca81404f2a42159a54f66b31bf67f98b1f33008366283d23d75271fa9572518004f04f45148a4524a54320e980c028027880838937296079e70f4d44709b088015730590714f2a5951cc08328582055029505c49353049838148f4c0b989565c5a522e41c53ca97e0c5f4145e561074c067882149bcaeb27939b2489c1719c6524200951211cca1650280aa3880ea4be51c40a2452130748f4c0eb924c39a994e0b801d105c16c5997dfa9062728e0831229e98110288314d5a2ef8ecb44b6fb6e924987b5eb5fe62fbf42eee0b9623a69c30d52d2d124b6ad30b25597f4532439790060ecf75af0a289a8a49413779519344ccc45d105c831304409745d45cc36c97b97d7e9947102a5cc40feedaec967928aee9258ecb44b6fb6e924984af4ec65f6bd6bf7198befd5297b1df4532439790060ecf75af0a29479519344cdc5dd105c831304425f49745d45cc30e489a89bbf4ed52c03e70d6924be811026d72ee61e39e8a64872f200c1d9eeb5e14528f2a326899b8bba20b9062608812e8ba8b98e489a86137710f4416c120331416da85f7ea41898220e07244d4309ba7a2a5fa7d24b2eac9a266e2ee882e4189af480cc5015420e032d5af063091cf2950780c222e249b4985d500157a051e544c123f4c16555a16d4b6ca3881448e8084b8fc18bddd25441113e80dca6959743132af2de2cb4939b223f2fd752ae4cf2d76a5b654651c40a24740412d4227b10e7a27a660300cc09e3814529539488a34fd841d3003774227d01b9502809e54404213886f95d50b2525a15a)))))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 189 126 696 6 344=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zv zPay zsec:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h5:input0 za ze zi zm)(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h27:(zb<=zi))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h32:(zs>=0))(h33:input51 za zb zi zk zm)(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h61:input30 zP zR zg zh zi zm ztheta)(h62:input31 zP zd zg zg1)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h66:(((ze+zo)+(2*zyy))>=0))(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h70:input27 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h72:input35 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h75:input37 zP zd zf zy zyy zzd)(h76:input38 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h81:input43 zP zT zd zl zo zphi zyy zzd)(h82:input44 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h84:input46 zP zR zd zg zg1 zl zo zphi)(h85:input53 zP zR zd zg zg1 zl zo zphi)(h86:input47 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h90:(((zx+zU)%2)=0))(h91:(((zg-zyy)-((zg-zyy)%2))<=zv))(h92:((((zg-zyy)-zZ)-(zx%2))<=zv))(h93:((((((zg-zyy)-zZ)+zY)-zx)-(zY%2))<=zv))(h94:(((zR-zT)%32)=0))(h96:((zg1%8)=0))(h98:((zg1-(zg1%16))<=zsec))(h99:(((zg1-zzd)%8)=0))(h100:((((zg1-zzd)-((zg1-zzd)%16))+(2*zzd))<=zsec))(h101:(((((zphi-zT)-zzd)-(((zphi-zT)-zzd)%16))+(2*zzd))<=zsec))(h102:((((((-zs)-zT)-zzd)-((((-zs)-zT)-zzd)%16))+(2*zzd))<=zsec))(h103:((((zphi-zT)-zzd)%8)=0))(h104:input63 zP zR za zb zd zi zk zl zo zs zv zyy zz)(h105:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-zz)+(16*zi))-(4*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0))(h107:((((((((((((((17*zk)-(3*zl))-(19*zs))+(4*za))+(7*zd))+(1*zo))-(4*zz))+(60*zi))-(8*zb))+(8*zyy))+(1*zP))-(1*zR))+(4*zv))>=0))(h108:input64 zR za zb zd zi zk zl zo zs zv zyy zz)(h111:((((((((((((((25*zk)-(5*zl))-(28*zs))+(6*za))+(12*zd))-(6*zz))+(87*zi))-(9*zb))+(8*zyy))+(4*zP))-(2*zR))+(21*zH))+(4*zv))>=0))(h112:input65 zP zR za zb zd zi zk zl zs zv zyy zz)(h113:input66 zP zR za zb zd zi zk zl zo zs zv zyy zz)(h114:input67 zH zP zR za zb zd zi zk zl zo zs zv zyy zz)(h115:((((((((((((((((1089*zk)-(265*zl))-(1086*zs))+(269*za))+(618*zd))-(155*zo))-(269*zz))+(3789*zi))-(431*zb))+(166*zyy))+(137*zP))-(71*zR))+(3*zH))+(83*zv))+(68*zsec))>=0))
 :0<=((((((((((((((0+(2*zk))+((-1)*zl))+((-5)*zs))+(1*za))+(9*zd))+((-1)*zz))+(13*zi))+((-1)*zb))+(6*zyy))+(3*zP))+((-2)*zR))+(1*zH))+(3*zv))+(5*zsec)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zg-zyy)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=(zY/2)
 let zd30:ℤ:=((zR-zT)/32)
 let zd31:ℤ:=((zR-zT)/64)
 let zd32:ℤ:=(zg1/8)
 let zd33:ℤ:=(zzd/8)
 let zd34:ℤ:=(zg1/16)
 let zd35:ℤ:=((zg1-zzd)/8)
 let zd36:ℤ:=((zg1-zzd)/16)
 let zd37:ℤ:=(((zphi-zT)-zzd)/16)
 let zd38:ℤ:=((((-zs)-zT)-zzd)/16)
 let zd39:ℤ:=(((zphi-zT)-zzd)/8)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 9 0 300 atI).symm clauses derDB thDB hot rpDB 189 126 696 6 344 cK (b 37 (b 18 (b 9 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (b 8 (l zh) (l zo))))) (b 13 (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (l zk))) (b 15 (b 14 (l zd2) (l zl)) (b 16 (l zm3) (b 17 (l zf) (l zzd)))))) (b 27 (b 22 (b 20 (b 19 (l zd) (l zQ)) (b 21 (l zg1) (l zR))) (b 24 (b 23 (l zm4) (l zpi)) (b 25 (l zm5) (b 26 (l zm6) (l zT))))) (b 32 (b 29 (b 28 (l zs) (l zm7)) (b 30 (l zm8) (b 31 (l zb) (l zm9)))) (b 34 (b 33 (l zm10) (l zd11)) (b 35 (l zH) (b 36 (l zm12) (l zd13))))))) (b 55 (b 46 (b 41 (b 39 (b 38 (l zyy) (l zx)) (b 40 (l zY) (l zU))) (b 43 (b 42 (l zZ) (l zd14)) (b 44 (l zd15) (b 45 (l zexc) (l zP))))) (b 50 (b 48 (b 47 (l zd16) (l zm17)) (b 49 (l zd18) (l zm19))) (b 52 (b 51 (l zd20) (l zd21)) (b 53 (l zm22) (b 54 (l zm23) (l zm24)))))) (b 64 (b 59 (b 57 (b 56 (l zphi) (l zm25)) (b 58 (l zd26) (l zd27))) (b 61 (b 60 (l zv) (l zd28)) (b 62 (l zd29) (b 63 (l zd30) (l zd31))))) (b 69 (b 66 (b 65 (l zPay) (l zd32)) (b 67 (l zd33) (b 68 (l zd34) (l zsec)))) (b 71 (b 70 (l zd35) (l zd36)) (b 72 (l zd37) (b 73 (l zd38) (l zd39)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row0 h5
 ·exact row153 h33
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row11 h52
 ·exact row120 h21
 ·exact row119 zh zi zm ztheta
 ·exact row154 h33
 ·exact row126 h83
 ·exact row1 zT zf zpi zzd
 ·exact row114 h25
 ·exact row116 h79
 ·exact row20 h25
 ·exact row12 h69
 ·exact row118 h41
 ·exact row113 h30
 ·exact row10 zm ztheta
 ·exact row130 h80
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row5 zm ztheta
 ·exact row121 h75
 ·exact row122 h82
 ·exact row127 h76
 ·exact row106 h30
 ·exact row159 h86
 ·exact row19 h30
 ·exact row129 h78
 ·exact row21 h51
 ·exact row13 h53
 ·exact row17 za ze zi zm
 ·exact row6 za ze zh zi zm
 ·exact row7 za ze zh zi zm
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row128 h88
 ·exact row8 za ze zi zm ztheta
 ·exact row109 h72
 ·exact row15 h49
 ·exact row108 h71
 ·exact row172 h85
 ·exact row14 h68
 ·exact row125 h43
 ·exact row111 h74
 ·exact row23 h50
 ·exact row115 h84
 ·exact row110 h30
 ·exact row24 h48
 ·exact row124 zg zg1
 ·exact row9 h21
 ·exact row18 za ze zi zm
 ·exact row16 za ze zi zm zo zyy
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row117 h67
 ·change (-1)*zg1<0\/0<=zm10\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row112 h70
 ·exact row3 h73
 ·exact row107 h89
 ·exact row4 h57
 ·exact row132 zphi
 ·exact row123 h81
 ·exact row22 zR zT zg1 zzd
 ·exact row131 h87
 ·change 0<=(-1)*zzd+(zg1+((-16)*zd36))\/False
  clear * -
  omega
 ·change 0<=(-2)*zzd+(zsec+((-16)*zd36))\/False
  clear*-h100
  omega
 ·change 0<=63+((-1)*zR+(zT+(64*zd31)))\/False
  clear * -
  omega
 ·exact row156 zR zT
 ·change 0<=15+(zzd+((-1)*zg1+(16*zd36)))\/False
  clear * -
  omega
 ·change 0<=(-2)*zzd+(zsec+((-16)*zd38))\/False
  clear*-h102
  omega
 ·exact row25 za ze zi zm
 ·exact row30 h23
 ·exact row28 zT zf zpi zzd
 ·exact row29 zT zf zpi zzd
 ·exact row26 za ze zi zm zo zyy
 ·change 0<=(-1)*zzd+((-1)*zT+(zphi+((-8)*zd39)))\/False
  clear * -
  omega
 ·change 0<=zzd+(zT+((-1)*zphi+(8*zd39)))\/False
  clear*-h103
  omega
 ·exact row135 zh zi zm ztheta
 ·exact row169 zh zi zm ztheta
 ·exact row193 zh
 ·exact row194 zh
 ·exact row168 zg zg1
 ·exact row50 h38
 ·exact row144 zh zi zm ztheta
 ·exact row145 h61
 ·exact row58 za ze zi zm ztheta
 ·exact row57 h40
 ·exact row52 h20
 ·exact row39 zm ztheta
 ·exact row53 zm ztheta
 ·exact row27 za ze zi zm
 ·exact row33 h13
 ·exact row56 h20
 ·exact row66 za ze zi zm zo zyy
 ·exact row55 h22
 ·change 0<=60*zi+((-4)*zz+(4*za+(zo+(17*zk+((-3)*zl+(7*zd+((-1)*zR+((-19)*zs+((-8)*zb+(8*zyy+(zP+(4*zv))))))))))))\/False
  clear*-h107
  omega
 ·change 0<=15+(zzd+(zT+((-1)*zphi+(16*zd37))))\/False
  clear * -
  omega
 ·change 0<=(-2)*zzd+(zsec+((-16)*zd37))\/False
  clear*-h101
  omega
 ·exact row46 zm ztheta
 ·exact row79 h15
 ·exact row175 zY
 ·change 0<=(-1)*zzd+((-1)*zT+((-1)*zs+((-16)*zd38)))\/False
  clear * -
  omega
 ·exact row146 h35
 ·exact row195 h113
 ·exact row140 za
 ·exact row37 h4
 ·exact row80 h18
 ·exact row44 za ze zh zi zm
 ·exact row85 h32
 ·change 0<=3789*zi+((-269)*zz+(269*za+((-155)*zo+(1089*zk+((-265)*zl+(618*zd+((-71)*zR+((-1086)*zs+((-431)*zb+(3*zH+(166*zyy+(137*zP+(83*zv+(68*zsec))))))))))))))\/False
  clear*-h115
  omega
 ·exact row196 zR zT
 ·change 0<=zzd+((-1)*zg1+(8*zd35))\/False
  clear*-h99
  omega
 ·exact row47 h8
 ·exact row49 h23
 ·exact row48 h24
 ·exact row31 za ze zi zm ztheta
 ·exact row41 za ze zh zi zm
 ·exact row43 za ze zh zi zm
 ·exact row87 h47
 ·exact row32 za ze zi zm ztheta
 ·exact row45 h9
 ·exact row38 zm
 ·exact row88 h14
 ·change 0<=15+(zzd+(zT+(zs+(16*zd38))))\/False
  clear * -
  omega
 ·exact row69 h37
 ·exact row59 h46
 ·exact row75 h46
 ·change 0<=16*zi+((-1)*zz+(za+(2*zo+(4*zk+((-1)*zl+(zd+((-1)*zR+((-5)*zs+((-4)*zb+(4*zyy+(zP+(2*zv))))))))))))\/False
  clear*-h105
  omega
 ·exact row77 h7
 ·exact row78 h8
 ·exact row189 zg zyy
 ·exact row197 h104
 ·exact row134 h36
 ·exact row137 zphi
 ·exact row139 h77
 ·exact row182 zY
 ·exact row198 h93
 ·exact row71 h45
 ·exact row167 h62
 ·exact row98 h44
 ·exact row99 h44
 ·exact row141 za ze zi zm
 ·exact row64 za ze zi
 ·exact row67 za ze zi
 ·exact row63 za ze zi zm
 ·exact row65 za ze zi zm
 ·exact row54 h9
 ·exact row96 zm
 ·exact row97 h12
 ·exact row72 h47
 ·exact row166 h66
 ·exact row81 h19
 ·exact row136 h16
 ·exact row199 h108
 ·change 0<=87*zi+((-6)*zz+(6*za+(25*zk+((-5)*zl+(12*zd+((-2)*zR+((-28)*zs+((-9)*zb+(21*zH+(8*zyy+(4*zP+(4*zv))))))))))))\/False
  clear*-h111
  omega
 ·exact row51 h3
 ·exact row158 h27
 ·exact row70 h0
 ·exact row91 h2
 ·exact row90 za
 ·exact row92 h4
 ·exact row93 h6
 ·exact row148 h17
 ·exact row61 h19
 ·exact row83 h26
 ·exact row147 h42
 ·exact row103 h65
 ·exact row200 h114
 ·exact row84 h28
 ·exact row94 h34
 ·exact row86 h45
 ·exact row150 h63
 ·exact row201 h91
 ·exact row95 h10
 ·exact row40 h11
 ·exact row68 h1
 ·exact row151 h77
 ·exact row82 zR zT zg1 zzd
 ·exact row202 h112
 ·change 0<=(-1)*zzd+(zg1+((-8)*zd35))\/False
  clear * -
  omega
 ·exact row178 zx
 ·exact row203 h92
 ·change 0<=(-16)*zd34+(zsec)\/False
  clear*-h98
  omega
 ·change 0<=(-1)+((-13)*zi+(zz+((-1)*za+((-2)*zk+(zl+((-9)*zd+(2*zR+(5*zs+(zb+((-1)*zH+((-6)*zyy+((-3)*zP+((-3)*zv+((-5)*zsec))))))))))))))\/False
  clear*-bad
  omega
 ·exact row74 h29
 ·change 0<=15+((-1)*zg1+(16*zd34))\/False
  clear * -
  omega
 ·exact row138 h58
 ·exact row149 h59
 ·exact row183 zg zyy
 ·exact row204 h94
end AgN
namespace AgO
private def atI :ℕ:=0x1332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad152294505d513a26248895122234448851021f43c8750e21b4348650c21742c8550a2134248450820f41c74906a0c416770bea0a2fc5e904a0810e81c9ba0640a81101938404804e19c2382800df9bc3fe7f8fe9fc3f66b4d61ab3546a4d41a62a854cd29a43f47e49092023e4788e91c27e46c999502344648c11722c4548a1132244448810f21c4348610b2144248410720c41482103204250498922024007f8911fc2404788e11a3f47e0fb27c5a87d0f91f03dc7b0f51e83cc790f10fe3ac750e927639cfc0e61ca3907193a1c4384389a23426803686c0d61a8348680ce198328640c6188308600be1782e85c0b6168700df1bc164c60580ae1582a8540a64c8290510a013c6e8dc09c1342613126012c6d8da09011c230d91b035c228441ac10c210410804b81f8d507c0f41e03b0740e41c03706c0d41a0330640c41802f05c0b41602b0540a41402704c094120230440841001f03c0746a0d303806c0d01903005c0b01502804c0901102003c0700d01802c0480800c014020d200600800800
private def atoms:At:=p77Pick p77GAt 11 9 0 342 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 9 0 342 atI
private def clauses:DB:=(b 149 (b 133 (b 125 (b 121 (b 119 (b 118 (p77PickU 10 7 0 118 0x691126f1be1999c678fe3f04272060291040b1c642116330c24d90a178c0328c80d056498444d018489204912e1d86a4b00803000700b26c9ae47804380581a0742d82a0c84c378dc2d0241504e3681c389a80e0d4440ae0501e0e914089a6100b0359625a1c21b86c0280e0581a0d83e20888340d847006210026e9cc0f086419aa6b1b46e1a0689c45a9b06d9ca7382009828) (l 0x6398c02)) (b 120 (l 0xa02680303) (l 0x4089202))) (b 123 (b 122 (l 0x2609302) (l 0x5d97402)) (b 124 (l 0x9e2680303) (l 0x6198402)))) (b 129 (b 127 (b 126 (l 0xa22680303) (l 0x1c87002)) (b 128 (l 0x24c9502) (l 0x22c8d02))) (b 131 (b 130 (l 0x5c97002) (l 0x3a8e802)) (b 132 (l 0x398e402) (l 0x6098002))))) (b 141 (b 137 (b 135 (b 134 (l 0x3488a02) (l 0x4390c02)) (b 136 (l 0x3b8ec02) (l 0x1204602))) (b 139 (b 138 (l 0x1485002) (l 0x1f87c02)) (b 140 (l 0x5214602) (l 0x6298802)))) (b 145 (b 143 (b 142 (l 0x5b96c02) (l 0x2589202)) (b 144 (l 0x2509202) (l 0x5e97802))) (b 147 (b 146 (l 0xc02e02) (l 0x2007c02)) (b 148 (l 0x1e87802) (l 0xbe2f0ba2e0a8298ab07)))))) (b 165 (b 157 (b 153 (b 151 (b 150 (l 0x1906202) (l 0x1705a02)) (b 152 (l 0x5996402) (l 0x6499002))) (b 155 (b 154 (l 0x3d8f402) (l 0x5515202)) (b 156 (l 0x4691802) (l 0x5414e02)))) (b 161 (b 159 (b 158 (l 0x6699802) (l 0x2388a02)) (b 160 (l 0x3e8f802) (l 0x4e93802))) (b 163 (b 162 (l 0x9c2680303) (l 0x4f01002)) (b 164 (l 0x2b0a82981004) (l 0x2308a02))))) (b 173 (b 169 (b 167 (b 166 (l 0x4a92802) (l 0xac2a8a82981505)) (b 168 (l 0x3388a02) (l 0x4c93002))) (b 171 (b 170 (l 0x318c402) (l 0x5114202)) (b 172 (l 0x6599402) (l 0x3c8f002)))) (b 177 (b 175 (b 174 (l 0x5715a02) (l 0x5314a02)) (b 176 (l 0x5f97c02) (l 0x2408b02))) (b 179 (b 178 (l 0x5815e02) (l 0x5013e02)) (b 180 (l 0x5615602) (l 0x1284602)))))))
private def derDB :DB:=let p:=p77Cl32 10 1023;(b 917 (b 533 (b 341 (b 245 (b 213 (p 181 32 0x128b8440dea91b87036175f86aa5c70c9fa04e01c20617866ae05fc7cf61b157cbffd32d06b721607262c17188edf1e062c1221e90520cb6e11020fe8e8e21028486d2df262c021792a4c39571c0d2247fe28951fa866831ba83020ec2f868d5a2c29641de121a89c232506111aa1c2324a6111ae5c2333c38466c8708d56ee11ab25c2335b3846a73708d4f2e119b15c2333ab846) (p 213 32 0xa1b8440a21f9008b8893f8e465298a080f29387008409e0c9ff8d0df90a0993fd3974a2c08703540bf2dc184120ff3427014c30e11dff3c31db418110fe3cfc5caf240f0c5bfa4e128ca549478003d01880c670f6aec09204805b0551c69fc165f8f507ea9714f6040dbebc1e645805b24204b2459f7cd5133fc0bf791516054efd24fdc4407c90180c470490f86c818c65371fb4035075c08be943d827cd24c14af19ffe804c94493fe325b31856f54547fb1cc16eff3886a72613c34471ab4181e9400873e14c98e1974b9409d523382084470dc2af390dccc01c34390ab4ec371e5ff387080e5e198fef79c38044e7c3232e1864)) (b 277 (p 245 32 0x1472268230c893294bf841063aa22ffea4c0de0a61b050b18e3f9e296c0aa06b886946657810a00307be04d8302553714253fc31e8aa0aa5206bc1ca1c8cd020c18502150a0e0d94f2f7e3985a24fc51fec7735418234009085c1dcb00c981c909c9ee0b1dfa32000044083028c68723249810a853704491fd067c4a5f38a151173c3ef0f7cf40722334dca83bf289002a3028d8e042a149c1002808891201bd760004704b0471052fc12c3bd060498f9c4859682087e20fbe3c8c67294775143488df137ee52481f842094ce3e9ea08100684833bde3891ae5b98e084b28e9953e83f928084086702c1408b3f8748b09ac0ada8e95be28f96be42024bde9a09b82ef90608290d6b7814a0d06cb071d98303dc174066cb72fa1387a45fc1249b3f2941024d5185bf233f249b3f2941e8a4779463f8ea28d2eafba2bfc5707257c740a50580428e296bc4304cf238bfbbd19c10ac40812fd1847a2dca70409315e36c7e3a83d09c2d086e3a7fc913fe44fcd50522b95a178423f8fa237e971d0c5311ce10fe9d8ce35baa) (b 309 (p 277 32 0x14f1c0020fffca25320ab3d31e702f7483061ceab0a5c90fe10687020518d026e1817ebb86413f693847f08fbf294a0de0a6582d921f820082543192107fa0cfae08b388c1810f1c370696c5076686bfc51c58c1943f5f7c7498134940836e6800b86342a52970c831a341a6e0951f8058b7faa6880c1382044d8608648e9b1e8a0a0206033c3c21287a54022270106541ad4f2cd83021809e031d1812ea38a026a3208a08bbfaa111b964be4efe1a61a6c0a02567c481b3e808c25fe42338842fdd15040937ca91044139052f84fbd9ea2c82c1898b02040d1d71470a19f0f704755f04104bdfed14b022217f35810040e812204281bb64589432f38341c1628fc52f4148108bc0c4df37216bd0407b2ebf0c20814a544f15ffdcc6068d2007ef81e137fe4a8268f06031fb94382c1d17a63837029e85bc81fd0377927cb31ca2753b7f0841fc07431c505f3581092bf1065a5163f2141027836c7e2a826004823860c64a2486e8b3f8490329021c7087f870863865bac0024217067003eb00c9810a06e42728b82180382322186e0409b609c860c2bb23869aa27fea8a88eeb064a6092e822c7f90608a7f8f88e78638522afaac08923e231f84be26fdcac9d9880866820a60c60c61af88e186aa648af926a623fe0a708ee305af883508da198e2b1d433f85bfa9c47f9443f9f6338c631baa) (p 309 32 0x1840b810aa6ac12a1cd1fe638204d5f10f030b02252b5022f59ce08c142bb62efe27842558e48fed9cc0979e32aa36fb9e82be239f888b8a283ac180009526947cf062e6b18204338029d3704005366fa8117dc3834a41ff31c1125cb83ca0e3d94b040817a6b82241d19a0eb12ce045eb2dc30395071121010b6901260162a704b925e102f9ac25e57f30c34039edb1e2982557d620fc2bfece610c6011d635fee8292080212e0fa810226da60204304153d183260d571600b5f1548fc6404ccaff180550b3d0a8443ff03fe469f305fd44045c5812f25fc0264c25f2bfcd40500e7b6c78a60800254297f605be8290c0815a0c18306939a7cda10f3000b666c1af47d41830e83921b8cddf88a0ab086b1e367ecd37844b7e1966b0a53fb9927e62a023021a3d88bfb618f89e47fe630246fed8718e18560268648b7f9ac0f74907fa6ac638dffd6186498c0a21827a10613e8246aa80f9c44932829960a6a8650fedda50409a1da08219a2820a22b6c2e6fe3072b1f48cf80a76bce509bf80877f1aca2a4a3fb4b830c219495e08044fc469282c27478b01fee3022786fe5a032c208ca064943f7ebb000a2ea09a18e10adf86b30332852b0847f68e8018f3fb8eab310673a443f8c21f8ce35bca)))) (b 437 (b 373 (p 341 32 0x493f1d39097f5d419f2d0146046818252ff0e1c9818adc18139c5006123010705813f458b2a030383b0d0e14c8ee08ab9eb960d21d39861903f8e25fed86ba4c0871f267819e3c6970e497010624ac545c55c8dfd010b1c7f1c38f306f64539833c002f50638901b68c08331c12b3f8982ac4821080b4b1e1c395027b82a1cff96110c8e2966825da0a63be8b3a40ffc82082fe22bfe68a79a28ba9c01b68298e1b6c3026ee282182c8b7f84362592689527a82baee82bb2622fc27f80033feb7df57e3242d19d6168c3109c1ffb4a0d0c860ba3017eeac65d60cab8218e1318865b0c0b0682c9a09a28a15c32fe0240ca38308623fe1ce7b0c1d89a0c08218de8023256781063c09b320450416b38233529615d484364907fffa080f26d920a8c4bb0f148ed0c0a2874aa41b7422cea0e18c620e2fb140bda17aa4f98e088a0fd441f857fdc50550c22cfe350a0a190bfaa200490bfbe2c71de598c09a9fb849ff9d653b72168cb7e85150463fbf0861aff6591ba0d19c13581577f9653029419411df2d8102a1fcd0604481061528e00442812e2c2a1020738b062da704dc31e6e1be1c0cf850eac4bb023d4a2e09a4c221ff2a0427f0a24fa8b21927b037caab1e1e9811a1419f0b740a5127d171460f1b1559710260150eb440283140830e05470c58ba6246a1025d08116601068c050704f086fbb81a3e4872f113fcc40490906a1885ab7ac7788d252867fa9d2272c2ff85a34ec353c4670cea) (b 405 (p 373 32 0x1fe84f41239114f9057827c07eeb48c12c7c645bf95267cf54cc54e414eba8d1d89b221c002b24c0912a7b82e6453788808c0924bfe0a61ca36fe0b61be6b020f248fedaabb030a0a5a023bbb8a8b0668c050fdc777a493f87bf2d4100e651cce39fc3bdd6f8620c45241ff84fd087e3bb6a2850657ffa6000134a1448f720e5853dc1080e4358c27ff0803652e316ff06115160446f940399a89b159fb84bf1202600586485a34f425fddc57dbe916051910a15f8c144d28339c11cf1824459c5dd1044ffc52410496452c747400808714f1df7d8d0b023fc5a198c4df942b0a7f17c42a12c8c98ee11ac21fddb1814ba087f1843f39844efca18ec234be79c8d4524d2722b4387dcc81801b28081320c1832e9b8222f01fe1bf85dc9820d049f433ed130f0830265686e0d870302e4999320d0705294460c0ce05070871fac98339c1157e2cfc4df8421efe2f48ee70306b20b611a6ad0dfeca9a007428e9e292ff8618e18278e682888306483e9b986db037e4819604981121428b026238017041a4e09daf3dceb08d3b58c79fb5a3bccc02b7211a500594ef38c671ae754d0451385020c0e1823c48d068478316108afea38aa20ff82587487a8bb089fba3b619ec08564af505892088dff18131cc2ddac614fc234ff68504a9210221fc23fac6b7540e208adf8048a29a187cba58a40a0102037843169c62b8c2c56e0ee83062bd490a6c19735c3d41307f8c71591d8120b5c17ec08dcc11a7f39900f0c9cc7157056605af302633ac2f1ada71ca016fc6108fef6dd6177c0f1a6a50d4e548ca30d2a) (p 405 32 0x344115788827bf0111435002c116ff06525f558119db56c42a4143f7b6223045df853d1f4abacef8f9f8438218af8b1f8c0920b60974820faa373a32214dfaa28a188122a0a9ffa186835a08039063408af16c9840371d831283d68011f827ea362bafa804ef8c9073e29782fe662e72da03e384ff2afe3784a51ec232ff73aa0b18100108b81f6620f00d3317f8c24041e902a42831663be1e5834390a21261cf8117543831283862e44e0a00cf8d8c7e2a7202100081c940ddc8511870e1c00207440952655575d00e7b3efb2601bc16e3df6ce30c9de4cd440478b3c83fc07e698250fec9244204f229f21ff3cc1060e1297e29fc3122fe11cc6339ea78063909f9a4bf0e7904f8ebc19e06fa4926a86285302148208954e0e0726063c028073db63c53041ff1513fc9ff7702227ce4c41411cf1d06121fcc1bf72d012080c3ccecfa71328fdcc40d21fe48081060be210e4b824015f823fa346efe38c88a7e218f9ca480d43df8c87fbec2420227925f18cf5043e5e29bf5470410c115709b18bf0e345812e041bb0641ff063c089860224539c1067cb9f034c18b82049a30204182359c19f51c3483174e04114fe3587df00ea1347e8a8205c96193c2c9063449a3fcb707610cced098db58c2df8521ffee12fc221917b0b469d842ff8c231c6a))) (b 469 (p 437 32 0x98011303251b931e0100970337bf0045fc91cf1aadcd6042a1d7068ad42083334a04c704d0532c16081c6ffd70530df16721ff45872021013301a7d11e0116040935c001cf041b599e29419ee0a34c1c42b8fee4816e0cb70440c08019880c334ff2cc13bfece604f81bdb80c6053d98329c14b2588649240280a0448123040b702152724e3e30f76813d88fc3beca31c55f311fd645108174c5c35f06fdc25fd1d390dfdc4475df4052be1665287f18418444904d0c9c450db0d56045c101209f000bc2e549806d99dad001524801cb5e0c19ae08048ca8668267fea93589bfee6b0a6b6fa1ffc9955ec702107aa8aba0485fef20bfb481862c260fe3183cf48b7fd25b0219a1a60c6d921bb5aabab390316788bf8299a18e196db177424cd2602fb1c491bac4bfc10f30d360d08118744fc025cf856598a9ae0d410e18e5545f78a802e5b5f0b9869b065408f1e05a7c6616f835214a850a838250a4290843f59e8018d7f5b4a9ac4ab157e32ec67194af2803ac97c2bc65d18f425e8a9cd20401dfdc2f7c670e421886a79fd6138c53f8439f95651e69a83ff18463b965f61872fec67084232aaa1a87ae3cfe984347f2e2165860887fc6a860a8c09efb69a6b905f9c1b8a04347fe9cc0bc3328433095a11a76b18f3f6a47b294eb157e17fc652bca10861a9fff2d042d05616fe7919c69a8208249208288268aa961d2100487eaef8a188116e826864b21aaf861cac) (b 501 (p 469 32 0x42601d4879281d69100a5ff6bca21117f290a083227f848c5c75602440a10a6386111208fffbd060ee194c0ee182192a82086307e60c50a0c7a88177a8eb307342082b8dffa288a5394832051da18e1a8c0823833907fae1831967f94c6d91107fe7285a467ccd3893f08beab84610b4252ed9517449038b3d5f5515ff3db1c914718034112ffcc35d81d0141974105714f9457fc53c53fcb88a7510456476181027836c7e2a820cf81020ccc19e6c9850e501296e8382001208022a066ff8f84c024c0d1e346781020c100621448f02041a4eab40925c62dfccdf88bf095e1087e53d4169f13ff14bf0052c58328c10450750410d515561cec36f031191117097ca9f53d050d7c4f3f93b19010278326fe31d8c6ffc63094e5063c0510199624680497e05f242f15f901976db057938c1027836c7e2a8274087023c0832686f9706051f502dc1a4e1804b81c21be0821957fea38f3f9cc0810e04fb50314f89020ce992724083660d370c84364adfdde7e86e17fc67f8ce50438c17c522ff54505d157f040d837d060571042a304d0414c38490445fd35616d374324f8c705d71857402a01ae4fff3e143446e5b821d7ef70ffe68fdaeb646738cb3996e54d41924f72b42ddac7158eff09fe2efd296846508ce3295c53922b95a178423f8fa2dfee2b2c615ac2bf9440e843f484690c0a) (p 501 32 0x8f041b587322638106048a739c30e0082f020c4d9024b8204d892e16ff93e14099aa0da8102838314a6e2ffcb109bbf083010cc29fa0a58e1f8c5de0aa29536a2dc40a193622809bfa20c61b0c38bbf970a416e457ec023ba88e4a22a0c283782fa03e8af8b3a2086a0fe80790b853a440a11c81c404708d00c2b665ff3a041870479d94e0ef2b209090ed48cd06cc198e09bde4e914b8400830e08f1142042a0e292c82f649f28283fa994c023aef927822acc0aa0c44c7e0004921ca57fe5b02fb43c3ca642fe88020e3141903a7e3a2c08dbdad0a0ec8948f00ae2040b1282c8251ffc842b7e2ee7b0622029f29278e5fa4080a02f860ae1002afe9d2b30350edab0afe2d7d47097ab0041f08d3f1c4aa28b4a0fc06ce21070679603f42b76918271cc25f9e6708fa477c031850272847f8c21f8ce35b4a4c9b43bc5dfd400628706d2cb0e30476c53c515b6581dc33c5655045efc33039496487fc34181ef1c9842e015852538083660ce705b5c1bc73fd72cb11a0d34a29c10c144540e05762438c17c57fc10c6bfc324d4065f33cb0d505460c04936c1b4affd906a7841fc17c304145815c410e5411c17f506b5572cb8e890104505704504f0c31c62858983147e11fc659fc2d40aa415040ffc258960a18565053da84e107fe3cff0619c3d1e429a4bab2bce3628617945aa0e0b12a6c79f007ed15021509ee09c4842a22be292b8a22ff89e3ae8c228811e2cb6865b6c724572b42f0b6a3e8b5f32c7b3a5614d3013b5bb185635c6a))))) (b 725 (b 629 (b 565 (p 533 32 0x8073db63c53041df24be404d451f09bcc96f3b35054039edb1e29822c9a703c42851b0ce8a2a3f98e09e6623cba25bf6a141ffa1c3257e828a58f888e3fc2364b79948082e8f1caae31834b7b86437ea3a18618604578208b1ce9b06901940244ff0a168971e1408708224817e938298b5c23199f923fb63865302d40cab0821343402ba6f79057eb80087889e2219fee8a08198fc5a34f00e7057907c946088bf084bcf90adabc42c7ca11fd7d3d49444127f0d9af70f50c5088ed96ca903ffdd6cb59811a7c0b307081410eb458d2f6cb8b068b8204e81b54240263f168d3c039c15e41f25182157939e4af85de272ea11fde9c89e80d2e18842ff8cdf40ca72ed2349c99fa4aacb622d000020c29b20201856e87b851693a69824ffe08ba84806c8a38604430fe1be931274514d38c110067c28108183851a07b8b4dc30d7c5df550bbdac6425f41293c44f40549bfc000830bcc20fec0cd8339c30d31843c538ff8550c71fc37cd60475411c14c96fe006a8063fc37ce606450b7f1227f7470411c7441217f3d85021c9a10a99c5824241834234385aaf527046ff0b3c84f9500520fc4445ce405d1d71c10570d72c325f0c800516c2372413ae04325bbc32e0602a8208e0aed961ce98436a39728e2901560864821867ae09618e18a2ccc) (b 597 (p 565 32 0xdc2e1071ec0eb2040af061419ee2bf99728c7faa3be2089f8208a0a6182186a8a98ebb028cb89ba047e9469e5a1063c39ce08433586e3bac777891f45c61c94800f7e11a6a50843f1a46118e351326740814766489028c28121c0c8312053754058b0fc014513ff68c04e3c6c00c5b0d264c37a30bd54b0c19450571cd94775b0d461f2d44dfc30430c3bd53e320e123f0291c3641558120255dc05147a102188113a0418962941a6e2822640a0be60428d06c4218031619d4e9382a90df818be2b0301249748bbf8a2f67ba38c78c48f3f82082286b30a64fb451e0bf03fd384003f3441e43bed330dd2a3f040045ffc304d3e5c0225b74b458114e1458fdf123efe9cb724fe6a82fca3fe342a5b80188f062cb7041153c513c9ffc324394800f02e04327106759853204181277200b124c0f1030418941c107794fd924840fc13450e508a1417803c325dec16581088413ccd42962260bff0a7f50ac65183ff240001893f0b7fd794902001d17078103870b552d1332013523e19822efea30dfe1400a568c3b98e62b0ce623c45fd423f846e28a8073db63c530430f59c5dfc516f4c325f0443c8cfc30430d463500e7b6c78a60e8a1e4b7877e201b7c397843e2672028073db63c530410abb36089260ca81463c481b244ba2e08803edc66ffcd1f90a0841f3389bf8609779298780118233fe58208208ebb02f82aa608c3365874865d278e5d250039624fe5c27860861bcc) (p 597 32 0xa1b847c233e90968618e7f286ff415d5df0dd4530410d311ff123f083bc51f9dc7518b3454cd04f05fc431dff0551459fd905d7c1518903bc58bba34c8ee0c27e9d98307407190e38b011284300161cda8e0a1360b5512238037025c085100078702553706c813801085832890216492873e5c48f0e9b82b342be082bc2292ffb778c112a820ea3a8c1c0054c188e095d6063025808d836e53828bfc23afc182e72725418913f3c40f6dc24f9cc0686e12a2a09604f60c994381800c2c78fffc29ce0821a7c08f06734355a0458019140817a9382577e94440110c01ed865b021cf811a050261c004422e0cfd63815ba4e09c90f844328a3fa012112bea087f52ed150442ea2f3463e29829ca810e049da10156041e046a60c3a9414dc310ba8bcd18f8a60f0421d4a3b7c0b177f3690245bf211a6a50bfe108427754904704b6fc014d0d20461653260c19495c75581e060590d3943e492fb308080151d9030204d24585f1c31c3818f0f7e1384aaf906b0a41ff8c6310a9f0dde718de761434cca0a0427367e12fea321fe3084a8a82abe2c221fe5f689e09f084004216d825ca182a825864864bcc4fa0f2b12dfe2da238758219228401eb823b61aec0bc044d09a9d5830b02241a1db04f7042247c270c491f9832098ff79ce504005384337ff6d98413432710590c50d36041209f0279fbc89e1af6cd30c10743509461b8eeb1ed61dfd88b8c20ffca17fc2d1a6a3b856338ca11cea))) (b 661 (p 629 32 0x3494d81a606e931296a8ec46c0811e0c1a6e2828230d6f06567f003f081061cd814e8382af060fd8258230fe98a69fecee730310cafe153dd1e2e58d225cb7042c901140812b7f99863f99b31c117d0074cbf0a75411fff0cb60c0700227f0cbdff1bc59672d812097005f117d2c97bce3e598a218a30078c8090c92fd97bcb5e41865962f907c5306c4e0bf11015d1114b6412901b51b260902044c404641344ac4191ffc7878ad4599529b82b8020404b953c23644025982b88608d1e3027d88809a3cb25970e81fcd3e5182021014336812122c095224e78d0e0cea4e1c899f897f103e219cda184225fea9ba0a0b60be0ae69fe3ca2efe3c25b020dc0a2183089df8048628698268c21e0d2d2c2cfe5bad30e1acda3287e2a806328c6118421ba423cfea5cb4a1af0909f941fa682b005a894208fcba1a6c0b533694ff0d2873d4ac0f3e11a423fbd21daca0a444a8521bed630b3e048ca3986841ac291ecab415c21fd390ac6b9d4217e1823829aa1d2488016207e44d0ea00e0fa2a21b2c2863f98bbf8ac4a18cbf18502018f3440c808423fc4bb6d415806496c10579449ff549190a8815c114600f0d31da60df2111dd059047b44fff21016903123407090cd74369831c74df6478c41fc48fd400438a041a9826f1d5604e39a439d9c23e8cbf4841ff846823943d900805c7b2ac671c6a) (b 693 (p 661 32 0x8630d2fe0ce00da3f38b365b820682702e178c07b0004e02123a6c023a885f087e467ca2fb8ae14c4e7a469fb5692f3a07ad14ed185ba05e001a0418d0a2c294e024facf38b1a869e704002007e2edbb35c11a079cdb61c583fa3418331df263e689cca6040f1a41ffc43138c212aaa0e2982091bfe434cc0e31439fe2861822a4cc9408e59feb90050287e0ea120f9cc0d04dfdc65f8de1e041f8f42466ce36e4635553b117cc7bf3150efc41f10d7c6ccc56d4d755584160ef40a5048062ec43829344c14848804b707fe1521ef347fe804ad188bf19d252d82b7c44ffc2d0943dfbdc20b4b7786a3b9d650c6afb4b929432fd825178bbc9ea0a73e059cf623c4950a2d289022d4817e938a27fe1860846424efeda3982124fb21a2c0b7b8a12c5bffc2c08a16089e08a83022ffebef8800272e48022cfd9cc08ca52fea2dfde74b074f9cb504c409941ec4dff5b4e0073be4e941812c2aa170a7c096dfdf1fc27459ae08043e7b78d7e3404dfd89827e66a16a02a5a0e199a03b2621e0a0a64022073c1d140810e0548323ffadcf0428545c75c9e042c5d6328ff34594518ffe4b41850ddeeffc2b10fe3a866021d01ec57e69f1cc3890120fc4505b840b140450204381c35030f029c58f0e07381025d870442f88bf07444a84e10dcb558c7cf80a728d4079565418e1107f758d2b1cea) (p 693 32 0x133fa584e11c7e311ffd0934e509bfec56a2834c08000cc2b5fa0c183fa95989722d17140000ded904a406d46c98065593504193ffc6021a4470a724c8a941c1f4838e3fd30c114ff2c18c300aec30659d36b5b958a1dd8120ff8102053c72a3dea71a6d27cc0c260042b72eacdbfe0feb9166b8290b4175f842174df0182145e00525ae1a8c1d22aff821cecb871008585d26d49ce08228d42b5ea08603035d011a87518345e740b3cd5f227dc30ec23f1398210fdcd247db0a1f18e04e944f830220f019e240a2e0906b520077fe7100826825b01220f6930e9b20ab4ee614fe627fca908c27fbdc80f42948abf65413cd1c1bd3f494fc624f7c10c912ff3d160452f4d6199c1f3073f08d28109bf0a2a098da217e240c1f06fa1189bfd8d670853505a1f7f08720ff30f15d0432633e73d8d5ac0c5bfcf27ff04b0c594596f04104185d2d561e00d01cec04dc0e2c3c9459c88c0ce8161987fc1c70a9db001e5420aca34b8341c1a8c01000eec09f3fca8f13a419739c1602ddf504105f15e05b82409ce705aaca1fcfba2d821a805d3181092cbafe0820b52d813fb63c58b39c30e7e52235f20fee14bf70ed65a82103173bff870b74081029a3808a1c1a0e2b895f947f695a588858f942df87a72862448a04a8c4fe0c4fb4607b8b35c11eb6281021c0ed071429b0a50ff3e7b82345da8d20250e446064c0296c680e8422a08e082bb6587d8b3a62a258269040650848220ff29618e1ccc)))) (b 821 (b 757 (p 725 32 0x126bfe217fc0ca8c3f1a4a1084611a2a4843df949f0d3e601767301620fce11bc6318e635d430a842db7e00003028ec83024c195061c0a6e0a12a04097831cf8d24014d9020c091225537042043c07091ffc499ba9c383126b824825cfeac688a08bffc638649ac0a5de9db88409c295b424ffeeb4847f59cfb0f7f508c214bcac2875c9041045dfeb5600897063061d31fd8c30450cb699c820ae52fea0090871428df021ee8b02128e3a695fc0edea5a0234fe4c25d7096210282e26f0218df2608b0acc9ac2983124ca4ce5aa27fea8ed966afe928d2b33e2087237923dfe4a21831d21f66b21be9b364b7e6bfebca58e37c1abb86630240495032cacf0071a8716c419506dd175e0f254cdc480664093505ec013014dc9805d0d420d5155fc2461c241018ef4e71402460d10cd0457febb8009494904b6876fc5558108fc47bf27fcf4b0447df53101527a62fda411bee00d7f2a6e6a96d08e7fa94ff10c1f1cc73198a1c1cc005d890082381c2850227cb712ae5cd3e4c1a0e0927f986f860e3f984a10fcb50479743068df160c5c92a1509ae097081250512de1990a043b50f540bb45c10c92748565eadeb1c6a20fdb50f7f308441f946d6ac6b794119fe8039c0ffced6ed6309fe1089bfba4ed28a15087ffcada35c0a1d04030a450101c70f7f052527360120d3e112a1985a5c9c613fc41fcda50b43359cce0883fbac2b7c6a) (b 789 (p 757 32 0x7809c86b13f838695c19788859b00c931609f1faa7c64927920eb19ab86931628cd640c012e023c3a0733f2a3f8174d8226062f18f3273824afc07bfc3bf89a1989832fdb519ca08e3f9e48fe58308625178b28ef9ccb95937c0d30e45010ab04198e08414e401c0c091819101a21f7e1497135f1d4146222f1022c1e10244cd54a7ce72c145364de8306240830bf5c810624281a69b82e063ae9830a61ca4a7e107c8219225fe7a6c283a7b9d61cec634fda29059f004bf0dc23389bf1ad9506aad06060830240ff5664a70402ffeaf21fe7395666fca50516fcf2591900046fc21a19cc6040ed061f802060d29f29c1826c98d10812407982e0146bd024b835c0e0d2424021494248390cb2ec3706662890e502dbc331b4b7fc35085e220f98a827ef290e62083ffd355073d0c47ef07707fcf404107bdac285426cd92e0890627c410887f98c95057afc21353d719898582b6d4a28120678d020c081060c0954dc1488352b4276843f10bdf177e5702a1dfee1184392b2a) (p 789 32 0x5f2b1d870a3d73f86a66570c8191581f86a1769c86e72643c34594a049e51e351080f4c2bf35d11bbe81f48dfb9033a9f809e06183ff0ed454468fc17c95fe38413432737c7358b2032bff32d4859750c32d8d08f87bd02c7c8c95fca31d72070414ed1aff177f2411821c505cf179d4605f687e414dfff4760ef51308557c650434069604f4580417a1f038074ba7c350103f6f0e491d08420aa1fe3b02807eb8e210236fe3603b62c034eb8f8687cc4b67c45392d9e1a050cc14f1c2541cd4885caa9c818902d68581c989018234e21e89008524e930e410c503c64bbfbd19c082108876a8c02618a6823c25879920afd962ae38619626fea922925872b2c8948505f103bc3a102144a3020c4970664381064c1b2e))) (b 853 (p 821 32 0xe80f550e4c746191c8f0f0d0e27cd8681902aaa1c885e987f3bc679055f2e4c5053c5bbe1a86e0caa0727b13ef86a1a832a01c87d66a1b86a16a4072075e7c34331186491d77f86aa6270c83ad350dd94a1f86800e2bdfc4540c8f0cc3107d443904593c3205bb98a280c48d008b0f864075b7c345c2a9a8708e00d8a1ca03c78661d59b86e451f103ca59b1a030b881105dd1601a2973f86a) (b 885 (p 853 32 0x11402ef16241d11a24044813c16c7e22897b3108555845c08be81fc927e82bcc307636c4dc4710dbd6bf88600850b8712164100b2624141ba440448087a614822e95aff88a12a31115441575f88a667f89144463a9b074589043f418311d5cba0276240230afd0e2393cbc8107257e5b3c443d8b67c35011128373d8bd7c3512a60aa0e4486ac2439391c9e1a236066207242220bae4b871a01b2977f86aa3a70c80e72f868) (p 885 32 0xd8a1609d9160889f0f0e2182a64171f88a1e6301e1a0250f6220bba2c312de1edc4305e78adff114111781405db1607d78fde01ff884be26a214fb9ed9e80c5d34830de2041870af4a8335c5219cfc430572b01403ac58050f3f1e5c430459f06c076c58732141c6df8ca1a82e8db88408481f408368b09a897f493d16091214620851fc31d7241ccb0c7ffc31c38c9f410c1c4134334f65811f1a992fa09301260cc96e0ee6f95a88e1836ed8f10cd7346a02242ba173d81c4940a7de1a02dc8b1202240863c95bd069db20df28c16d4886031212b3e17223aa830162c4824b84701890)))))) (b 1301 (b 1109 (b 1013 (b 949 (p 917 32 0x859744a710c1ab0805563d160f406872a7a2c04aa17004ec582010ef0132c58d0291938655a3458d03810e0ec8b02df69d25c1232307b1458b1a01844f478f10c15320b6fc4504a1ec3c077c580e068b99115c12c3e20fc62ffc800a7e74b80f1a521584bdeaca18f28181a79e557162d8018f060cf70514f77554f4585890be2a10f8c8023522f087149029cb6e210241496df88a096932f3e2a039acb978883b47f6aae17a10911be0787bf19ca1885f2e3e87dc4525be50dce6283079f0f3e2182479172f88a08a418982ec8b02489818081148d6e010c9320f8737e58c1f80c1a8760ca686b9cc0b59a0844818b002082dc1c83598b77888085480984ec8b0) (b 981 (p 949 32 0x585bff89af04570f80f257e23026ce4e34ff87261f68fde0cc98e1830d9f18fb7e330262e7d407e22066277cc29e2206456f60ee21836172fe32a3f15d7428353943000b4df94e5091333f93160a82d9f0d418492fe39f1e46604cee0331a745205801156a53ab58d910084359b89c38b01e083119a7c0930169f96e3d400042e1885a9a09102d90585c48900e1166410cd63391d8414165458007baac88b8b0ca1b679307160b853967fa62d36ec407e88e631c4c4103630584224248340e64cb3aa3438d31680b3065d3704d3ca5f84842dac097166419ae18b9daf83834a0d008d3258074a0b0253efcb27714d84b44a60552340dde2c5805bb4e99808b00d3072b1d808b0) (p 981 32 0x533c7884fd719011551dfca3f719130853f0bcbefce8572037f9467b9c2938d2b282142df8903e8ce21dc04f01201078d1105dd16056c488801120110d1c04871241202507af4b871a0490b3bc132916490a0c60fc515827a4055044e00b8a4c38d009e3f8b7f9e2ac10ab6028a16008a3b28b032549fe1ecbf15d189868e2106ccae1902343d2c628b163424cc4f81a2c580fc2b19fe23021d825127aff0e6f78fde0cd98e681151002a3c7ca8dc60fa92bfc78f3dc102987f8b401236205389066cc704d9c6c797f078c0a9f67ca71c3263bea104e2c82058eff747f31e2c77046dab1c06448d746c2c980e353d86ff11835173de05f110302e28d0dc410c7cd1d06ff11c1babc7f135e08ae))) (b 1045 (p 1013 32 0x176d7f09996f0327c96045c15cff80e2054a721c10f3590fe8fd85063b82c97fba3f991123385ed0140ddc3a1054880469f0124c3948b848881ca8fe004db34505d57614a70528f921fa30a2a861437ee908a08281c3390a090d095e34bd47bf1912c561fd3321e3424845309fc1e0b1a40616b2091486340f864ed9c4624681f7c28b98d8d8d0571a258b35d11a04c22f9cb8c83389484c013b1a07c1b4e0e0b2634246603e1a820815102613b2340208420bc61ae2341310f3e88850078d315f6e7414404e825dbd82430709fe049e21827a17f821933837824b0709fe049e2182a91dfac0a2f8cc2c6be06077f68112d5096ecc5fe489e22f18c1108bf1ffe5286bfbd905294ff09ca) (b 1077 (p 1045 32 0x1408baa242b5d67c97026d87b86fa59e390200da870e0e935a4a064c0bcfc02410c58eb8411e7f6d50ce606d58500ab98dfe2653f9908080ad189bf26ffb1dc9506bc002d64bc2d54f40c982e0b87c7808381ec910087c5030591af81190f930094461884506a5390e6489fcd15f142163f1632dd3185133f319e002451773cd047348cc2bc564775660c38b522302d3a3b8332106004200a12ae4406643f0290e3198151bf8e1124e81027c8703a8b9e04ff8847e422a02200a0c49055cc76f108bc81f321040c32e760ae6023c2502ed54424141434749804e4f091097d64c417f32d06a08b065f7f44208010794b70fe150305dac4c0c780418a70b82530c86450021c1b020c7757086e30781c063497cff847f31e2c6718c277c11a04063494ba2e3f817b7420a969c88931c02b3fdbb82c8a1942139007b25ae1a4c) (p 1077 32 0x70460f3e18033d167e77fcb54d2267c00325c8ac15c4b70c26092d64adf4680cdf8280d8d4c2fa871f94a08412fc80b1be0d290a2c97fe63a00700a4138ac61c36fa342f041574c484ee001482ae1e82845ff0fe85060b107954a0cf70614133bf814d4c70f12cd28f2a0ce7050bec79c001c422061c785c673a51c155d589ca2f08377d479ae680120c1069b2d9854a24d8135cde7e18e2d608a892f821b66b1bffc31c8a8114f2610c744d60154dd80a69b840107c6859706c3f05808d57106774b2d9c109fe0f200e2054a306538e1fdfc5df0bb8029460ca707fc2ae88408fbf8b3782de2822b2530c8804b901a13ec5db162488ea00519d49c106086ff2c460c609461f1141b9f9f49487fd423bfce32945520bd0a0e174834a4b82580f503c00117e4382041dd0258848009d494e000421405318042c82149325bbf818e0528fe65c192eb08e7f8e0518219ccc92e)))) (b 1205 (b 1141 (p 1109 32 0x390411512de1a850145b2c86bdbc884a65ef0a05ad9a0a02ec80981ce7c1dc12264ecd173439bfa4b8b24a7ea1c1a94795752242b33159f439024b2d070084ba5e1a3a0d2de81c1a350be21c3160c8631ac1f14c7be89701799067257ae18b0c93278443f06130fc507991e1de0c1e900e6b93162c0b6146143a9682815f1b1e77b283a9b212eb25a0a0108263131e445d3970c55a31d170e1196920443c5587bc784c4e112b69b0a50b6f8487d96cf86a) (b 1173 (p 1141 32 0xcbb6264aca2c0330387c0e120e3cb44402104c0029ce93ffe18ab453863f195ae59fc744a0ef40cd160649024bf94e0f0821fe2a0216cf90a09f8110b42f80d08f0085844828d362dd871b0ca9fe63928f5541524068478078bbc28240b664838142b912c265c58776069e038080388c396138840910a84a888c08903c0833203bc8b01c73e111e018150804265c781ec8ff3506147c93f21030ae40a09fc7461c0208089434f09f463c02260092234edc86100943fcb7461b8460adaf70e010c2438b1be658933f4a70534f91791f7e2a83cf99af410bef90217b481f9aabe98829611673c08ed11098e9337040c4921c6c0898744281287fa0e) (p 1173 32 0xb68a0a133da14038bbbb3224c99c643a69e7a3118020c303ac64c0b2a02b1282402149904b00009463c677826204ee0af8857194e3fc05c16b13330fab1601177f002f020f2e7c22017c77fc802e08f24925ff2983ca28780e130cfd4858880082d980c463bb0e50061c044c0ef2440161c169404f58c78862c7b3345950a1c66429c8a0a8a260720b43c02262811a64ddf830c55a2dc0600a0132494172e440336da0ef2242f441a3efb439315689756583020c48b576a985103817939c9afca095b1210a21341c1b5fe7048f760688ee111c27018004f145b18d04d544a023109208492588bfe0668b0e97294e1ab07793c8900851f8b5419058883bc9300a580938eaca2d48f0))) (b 1237 (p 1205 32 0x4aa10b91f0712157e32de95af099941704597c7997ac581418d6826d8aeec7b2985cf40b2604b833ab817794c3d5c26d94e2e62e1130384bd7010c15cda35cd6c0f872a05be1a18c17161b6a4838200ef1aeca8b01a0b20ce4d58b0184946bc4f1a63e10f0d381904a076105c1cbd6c780c896cae34484c5c09e4982e69bff8e1f3e2a86dc4e31181cc6603c022229b1ad895fe18b180f6cb710813440e48a024e2f4a0a027ac64c0a1fff2f30febd0a6a16be5a84c4000458b1e6c093ffcea5ca6b84a5ce8502695247852d9e1204bf00051043b4c2c50e04989207f9ee47f49a0e073405c1d67125040e5b2679dbc730e009222021db90c20149f0c72f258a84025f06cd110) (b 1269 (p 1237 32 0xdefe118b033e09e4271d78e418200764936b3c0bf0448df935c1ef06010c357e0c22c97fdbe201e7f318140aa0a0305024bab1bd31a09c706096398033c090b1d7922091de7896512014e2783043c044c5b2205080021969629032ef4df931cf0a54439087587a3850df931cd3ef03cd44dc5bc7254001d8b184846d003038dbe8d04e8794641207ba0b82279833a3eb440108382b463aeb861b80010b63403d1064109137610a1923893a4d7e81687cf8ca4e0b78c3f42578c60d0f05005c873fab2203108cf30e000380c90271108ca44033ccc06900c01323c0a1f785a2c14b434166fcbc380f800224d0bc580433e0654791cb1438768d179ae) (p 1269 32 0x66524c8765160b7dbb0f4664160141219c558648a32fd102d8702d33a86d08e0ac8044052d0b0fb99fc3e08e2a03fc2cc0828917c8438209878bc394df22500bc816c68050cacaa3c0c128c7824a838411c8102024086d8cc757947b4838383795ce18e3887fd802030fed4f229339adb2cc0002035a01c65b9a172a0b2824045463f111401868066320c3af844038c170483fe075600022abc960ec47ffd980ffc5af2101281c222dfd1b11568871ec20ab4380e311c23098614c8b580044004f820d0a4a7f3dc31f1b1e76cc6082c1129fcb7570565b28900ea3b6188214a8f3a3a5c0040420118b84db3dd75acd02fc082246fc94e1a587466994e1c184041c8ffe63821ceb60c1428f1ea668132940b12626da4e))))) (b 1493 (b 1397 (b 1333 (p 1301 32 0x41d78641b40388899d6382653b8cb7044be2214991b20c5421a1cb02f27b82268281cfc00840bb9f468049c756c1450a2a478060216551e8d0073e92e78e046186cd0b02bc0614aab19378822b8cb72c4bc1225b9882cc8270e5719aebe13940e07e341e2b5e0f323c0ab3d0a53eb8328cc0402ca0902dae9a0e070195631a7c1601362021db92849901f0a70529f91791f7e2abb418053b70881045a2d0b4d549a1e01980324b5301bf0f7d6c772fb0180f9b9181bf0f68043db29c70b004387641601ca0b82889922b624023b610830c99752084c18a104055c26d9ce2b0cd8f580069e2a0069354104055c26da6e) (b 1365 (p 1333 32 0x24d4c281511fe0d119ac0290ee18089508b3f070ebe11088389d347558b02e343874d09020a64bfdc39ff4b2288ff96a0d3073a6415c80006a6538b38a0141a486ac143a50681720943ee3880a5cb0ab45ba48342474c1861c109a05b83e812a8d0fa16a3892c8143b5c3a30c63c01e10a59d89840cac84826d9ae685ce089b318b0394d14238f844590df1d866c7912affac2c2ad16e2e15e9712e45b516167062c5a99141cd4c43fdb3d51c9cfc2b17d2f3194eb658300c006a10b44c3bc1814ec8ee8624b34280770904f70190d244465ac2d141c1e649832873ba5874a0d0b8a39b0e0194160d9e5f0671d20de9cadf45837aa4fc350ed93634441a2e44683044a7f31c17c042890a4cecd074c3862e0bc9ee) (p 1365 32 0x7645693a6c581c90051e510490a39dd0c47393cb1ecdb7e0ee0b27bb3ab886090f261482d3284ed8527027d391447794afb24d328aeb849c75000b433b6131cce4391eee48143a50587089c2021dada88f01eb2d7898fe110822c023091344d7060010b2498062201a42c2c2818f45074db2655014585d907816b2340496c492daa6801241c0268780d9e794400d5906815ee509c1cc96c2914e430c50791cf0c71df85b83b5a3e0720e3419141e59f204430a202929fca73439362469837d3031205ec11411c4253f518b63aa00010394521e013d6868c712019be8520e0303bd004e01011f2c0f8a2a010c37449fd5eca1fa0437cc7fcd6050c3363df109fc4055c26d96e))) (b 1429 (p 1397 32 0x33cfa396c48367400e54048acd8e7c01f882c93292f3dbeaa98717f9c190481fee4110836c00d612ca7bed01ffe73b40127d2a2097f316d9c0320fe01906fd357a2c48564a068519b9020424242200c5260dac7fff0e6e3814220611bfca76f1c4df86c0c341905185230454c1c74880054987a34d80dd126c2c0971fc487038538414f291ee0809b7f1be00840b77202918e18209b0c82123c1a5136cb72e1f0961c3817cf4f016f4cc7066e7d2c38144c241a500421007cd01a4cb804b10f5a403f2cfc0d129c9e01e586e1995bf0a0fc0b784400a3e6a177ee2058824039ebcd46b0737a6439240290b084b83936c3b7021659ce1a11fd286012280ce1b64aa107964871a38b00103e59ee0887fdbe2329fee35ae327cb5318192e1874a0d0) (b 1461 (p 1429 32 0xa637ab4d5b160300610515fa2b501e336d9628d00d04db21cdaca6c29345a51626fa4928445129c1410c0851e3c2ed587068f7344e743994e48739f077140669b3e18f3df0879c059c14c05654b1f0880400019e714cd42968888f1a0c87587e11c7870641eb060da60b82e6038a1c07bae9fb202d0e38a49fe5b160e7a3e74c57140332b3c9af064df814204c108f4d070c49b786c7a702066c014140933fce75005c7911c288800c0a460b44870344e705bd354c8c0b106804b361665783024dea3670689ae1dc474500e431e19b05360d7839f142810a042084a26da6e0ea1e2f97ad8b01803b0cd8f2255ff585855a2dc2364d4310e151d6c38059c147cf6142014e16c9841059d2ab22f5f08101433902165a0e) (p 1461 32 0x593637bc624bc4db25d0dda140220ba85208dc3a202518b0fa0bd7d352140b92064149e8a90e01c603229914e4191338c3e333f4b786491576688f39f0877115be870e84cc4608938389852d1300839605397ae8d48d26ff94e49000f05a8d21a050a4cdc7266d78700d055a31cf90472f381d0215632207158c529b120122e06e1b44d46114709800539db668b0f022c5ab11288a2e4ba30a01412bd6581f15031d1818513f4b977070018c66b9208940227168a1c38fa4c0afc0010678271969c3f92dcadad9f0d52e129f4394125ac95be8b0b38322d48300a5bf39f63efc5561874a070)))) (b 1589 (b 1525 (p 1493 32 0xc632099c103a40b6440374794149e7c45bf097032a3ced99621ae425c762814e6edc45a82d94ea80615a9a01dc243791064b0f31b138cb898ab44ba6181c1eee96061f1e441d61f866284261e1a036c29916a41880ce813d12364cb3dc716264618bb9a0641f58320d58300cc4b6148650dbe6dbcbef90673d66a16be72940305e19093d6c780e80636ee6401221f5b29dde0c03910641c29942914007e03c848019b683755ca13934eb658300c007cb4443a4128c382a0f98a98d97844d1100922462c9a160b2370a8411463403c6547868) (b 1557 (p 1525 32 0xa818c9843296340245e176219fda1dcfa76f08c96f7f08c387bf0c830c4d7a1a07a11a01267f1c096004905b4c93c4bfcd60f0d19a7578414a8c4b29dd0f76781a10038108083953a02d1ee0fc1d8004ad0b0cc8dedd0f915c5a33e408e05806421e793628720ff30605dcc9bfcb61d4415bc0cbc0c2e3c88576f8f1c3eefc887878fcb61cf086fbb801d3c72f147ca40ed8c328c18f2257ff01e0a70c58ba6264a14c26412e38cc184b61280042411018cca3667890b80490a91201114cfab220883912ec2bd1220008908b92015514c82406790da0dcf0bdf9b0e030301153ba30034652201070b0b030f774b079b2610f2e119d9030a4302000896a5a91a01014c4832a3cb83bf3d093136ce7218d8788d5960b84ad130) (p 1557 32 0x27e2023bc2d461260cf5530c851266433080c5954abc1d5f26b8b8326140d20bbf87209d8e5d15d0c6f689b65383460c5b3f064b08134f057d111dd322033cf90b523f158824850a2479217580b35e944db3dd701bf957aea5ca43baa114f01c3573f091388bad86e08630678701813d7c1b7120204d1a67c98e0838123748900b9a18083a4c184ad910487c89c0824290d0ef20508925afe8916fe5a8fb3489b6238f43363d60021fa189b65b98c3cec05bf4c680463ec16e82de5a7fc83157a81381516a28824e2832a3c96a9a8498ab463b4a8c280e4cc348381653d087008e070eaca580d08f0dbfa514ffb1857f1bc8ff96a))) (b 1621 (p 1589 32 0x6405c181ab07a11215f20b8780f21403fd06430d1d8103567a791e03b1080f21c86104628034110770d793136cd71f3dfc230cf30c3207228331789a328b00cc4b41486f04da0dc19b0601b8405a0e01b60b83f4064367b8d30e01c801cb61c82361e25e0c62c0ce0326cec490ca24910ff2511499d6e403b7f358c20a2a1e242803c2b64c199e25ff81024922f7e44d80102689ee3a48464e1206041365ec439e280045b45c583443877380d59262ad16e2a185020dc9a41331910363f1af6e84a6421cb2321e2f66422ac6440d16d0a51a3adaca24030c186101c7f045b7294e) (b 1653 (p 1621 32 0x167065d7064586930a0286c20624cf884b81792ddde0c0e5a2eff0d4924af1dc240040c7e053cdd8c78be960c8612a60e6a068e1ebf264c03360c12d7284e4c38b94370ee83322fbc4001c58a204c4db39d9d9687e4101eb4438b11328520db05c3433eee0a5a1619b5864961c8634b3c020ca83478ef912626d9ceb9dd7b896a58b01db0fc964b15cd43c78e4c1cf4276d94e7ae070da3b3cd8d0550a06dd3f5b1a01253f4388b36d8ee0929a0409502ad124274c9bfe63933f06411bcfc290c4df755841aff4edf2512d548520a18d87ded48b0) (p 1653 8 0x3a40ca601851030a0061360c3e02eb2032)))))))
private def mkDB:DB:=b 181 (p77MapMask clauses) derDB
private def thDB:DB:=(b 629 (b 405 (b 277 (b 213 (p77Rp32 7 181 32 0x142838102040aa48911a3484bb810204081020408102040810204081 0x182609087f0c100000cfc300300cfbc00000aff8000015ff000002bef000002bc008ff0604083000c000000c000020001c0000) (b 245 (p77Rp32 7 213 32 0xc18183060c6120638d12182c409a808e09024c98102240890228081 0x6fbfffc9fef46f790bdf52f6f74b7a028858502fc204104100000004000ce6b2951a04900053541081204808) (p77Rp32 9 245 32 0xd84816260f8bc1607be0781e0f07858200207038040109868181205830020c010380403 0xae20b7bcb1ddc5f70dcf9dfeee2eb6fd77f85545db1e0bafcf839fffbffff8010f21bc0f83f0020041b83c0f21e4068070020940380402412c0b80d01a0240682604c098118235b30df63be35fc6bfb80fe2c6fbbc7df6f7dbfb3647a9d3a0e81ea743406787247cb6ff))) (b 341 (b 309 (p77Rp32 9 277 32 0x120582c1c070381c0e018302402008381976078384e0e0709c16241389c380f10050143a 0x5ded917dbf2fcbfcc690cdc2ad0e3c3db0f6c3d97fbabe48dff34f343f04eaffaf8000081d405000000000108310620c4000000860900c00600c020040080220200300600c06004809010b73a7bedeedfcb17dbdf6f7dbd3159a2fb7e3f77b645f6f4cc478bede9988f17dbeb1cb1dc3839969b297de343f8f17c5b3c33b833b) (p77Rp32 10 309 32 0xad1d0de9503c1c9c81a6cdbf0a9ee0420e8da408c4330041c0dc0e0380e04c130a802038030040a 0x1c7f8ff68dfe925f0297c0a05028140a231188c580b0595cc6631885fbe0201008040217ae512895ca56796659fd7967eae263a02c1cebfc02ae0ea3036d807bc02ae01570055857ac46fe237f11bf81d4402c013d509ea84f5427aa09ea00b00093c015600d101a386b148fa40ba605d302e98174c07510ea38058014a60a530dc145965e6e58d7e3c49de05df9a7f8023c063e134f02ef8023c011e0047091786b7c35be1adf01a1824ec15f60afb0687824ec06fe004700cd855ec0cde066304e001eac057c02be015f00af80686093b0257812be2e47a5ffefafe00a01e09e03200a00a1ea2c62c62c600e0fa1a61a60fa00a01e00a00a00e03e21e18605a0f00f00f00f000e03e0fa0ca0ca004c7df5fc01403c13c0640140143d458c58c58c0b01f434c34c1f401403c01401401c43c07c1d430c0b40d00d00d00d00d001c07c1f41941958de1cddbea7fe7f37f009c03d0904173009c027066c6ed0170ab127dc9f704403e7196c65b0f9c0b901707650d846990ac419606581960658196021407b0f9c32d0cb5c965797f81b41b000901881b4042009004854c3e61f30f9849824c04d06c036001200900f802401200a03680ac2f80f902c04cc0b00a805402a01500a80278a8c0c60636b8ff052401d0254149019401d00743fb176c5db176c3740dd01c206c41b1036001d007405f007401d0080149020c4760bb410a044010a07e81fa07e81fa07e80ef1fac12b04adc92fe008c03081dd016e008c01185bd109e213c42784f209e4008c0488023006c2dec06d866003d20a8c16f02d405460b780cc82d405a80b5016a02d400602d4c16f02de04ba0975ecdfe013c03d848305ce013c02783371bb602e4ab193ef27de32dc65b817301727cfc765826b0ba81f3c37005d40f9e158c37006e00dc01b80370010b30961f3c3e7865b0cb6f5f2d5de3f633fcfa6b5ad53233da39e35bcd2f34bcd16ad1bf1e53f65c0c8ceffe5aef17)) (b 373 (p77Rp32 10 341 32 0x9c0e04027040030080200c0f010100500f0880100c180500204c0373c0358c1701e5e05a730d040 0xb7bc6a646fcb1ea93d9d2339e37bf4ffff983fcdc5cd94bda4fcde8c48dff45e0dffc0dffbc6ff18bfffc00e07f003801c30e09b04d826c18a14f0a781ec0f603d062866c0441930ca83340c806403201900c8003001864c07e003062831c18ed7c7ffe0040f8010021844588b1160c4318630620043383f00218c188320640c81903201e32c110310620c4002dc5a97efdf8bdad1bf805f843e81c08079805f805f802f85a289438943894380e7052200b005d285d285d282e9009c802f803600d9953a83068306830683068306821f087d86f906f9035c835c8508c1e897bded68dfc02fc21f40e0403cc02fc02fc2d143614b64c4a1c4a1c10f8291005802e942e942e9417486c2c36143614d85ca9d47c7033a033a033a033a06f946f9401e410f843ec37c86dac1ae41ae60f8b31893fa5ff9da37b5e31bbed5f) (p77Rp32 6 373 32 0x3923124cf50faea5975ca0c30c10c3c27a90581058136426 0x64bfcd2fe95f24bfc5aff818c8d5df051a3c64ea7d3f8b193a9f4ffec67fc48c7f8918ff2fffff467a3caba4bf5de9e7d0df371e9bd6bf9b8bcd70efb51893fdf7ace5966f17efd3f5325bde37)))) (b 501 (b 437 (p77Rp32 10 405 32 0x500606c1b071080b82f118280f03c08c1c07054052318c6220e8360e83a0e9810501b04c1c50c0b 0x1334bfbf1fe3fba63c6bfbb30e77fdb003c080000400506142810001b3630a00280c00000000138b300c1983058b1d89d3bb8f18fd5dded9169b7f545a56f7974f8d7decff97f6a5e646f9ce56797dde646f9ce56797ddec8f3ef5fd897d1bd897d1bdff8f4dcbbf49bff1aaefd9d1fecff291e03bc569842b04ee03bc0778d73032a01dc919964f2c9e106c1068aaf1f3e3e7cbb787900f20181030206040c081810557818b67d6410cc098f9f1216242cf59890e7b67f948f01de2b4c215827701de03bc0778d73041a48ccb27964f083608345578f9f1f3e5dbc3c807900c08181030206040c082abc0c5b3eb2086604c7cf890b12167acc4873db3fca4780ef15a610ac13b80ef01de03bc6b9820d2466593cb278790083608345578f9f1f3e5dbc84f86040c0818103020604155e062cad3904330263e7c485890b3d66f6275fafd6eacf7facc97c9ef3c8feb3246ff3bcf23facc91bfcef3c8feb3246ff3bcf23fff03cf701c0f03c0f09c0d18c7f1fc1b0343706c3706d3b82e0b15d8f118541181c0701c0701c0dc6334c1b0dd5755d493e9bb6ac73fcc0df58dca7fbf81cfe170381c0e01158bc5e090482406010080c0e2160b1c603005028140a050ec56b75bbd5e89633) (b 469 (p77Rp32 9 437 32 0xc7838060e0783c483a1206c30070802c1620170581c180105c1c260b32a3a1201040361e 0x63fffffe0040f83f002004848430c621c4389518e18c0083118e004000000000000005342e14c3380312a254188310620016c58ff6c77f3efe7dded917dbfef2757663c5f6f77b645f6fd77025e6f1e269ca18d05a0b6ac62c6f8a8c2ecf69feab0b3882eaff49fc7c24f943fd76d8bedf977e3c2041e202009d7767ef81017d4a95200000c6197511b457803a5e0217848040200008020d08844060300804060d301a0864a0884422040000000442225cd19fb0a75d6659f3b6a7db) (p77Rp32 10 469 32 0x29845c404028046cc0205c1200802050200081204e2003812030010041400803030160581a00c12 0xd8e4ffffff00207c1f8010020fc108000821041800100019c188090480241203f0620fc1f84b01602c049810fe02c188315bfffff00207c1f8010020fc108000821041800100019c188530a6190628640c8254180300a6854308300620c41dadfb1deaff8be00c03201a81c400c00608ac1f81f90fc827403c00c0060030166144059854413a09d069915c1a61740ba0ac013a01500a82cdae98d49fe3cff37fd7334e2ce7f246fea7be6ff93fc0038031009a0c9c0038007011a0a0c0b38167010e00c403180310062001c003800700ce031c031806700ce019c0438109024401f00958031006200c4018809d7b96be597f48fb3de3fc91ef747f8992bf6f0d2ff99e7))) (b 565 (b 533 (p77Rp32 9 501 32 0x1008040abc82810100100c1c120f03c060e0f0381c01118883824110c0241f0c0383584 0x1ffd72a08fff80103e194008010860000008911622c2983112a4ac178010000c44c83112a0c43185312a0c4188310620c56c8e5f4d9ff2dbeadcb9b8d1cbf1e7f2dbe73ad2472dbdf6fbbf7c5f6f9bed739beacd18bdded917dbebe4f2527726cabec6fffcb3bd19a6597b06597f63f57271fa7fffffc0081f07e0040090113e000a094116e0042580004a1044b83105225c148b511a2344690d40a0348688d0620c56) (p77Rp32 10 533 32 0x8020040100400b02c1703c1600803018060301677ddf7f42000c2a03810070340a004998130100c 0xdb0d5c53db0d5c5395039503938bac758ecd2b1dbcbdf41effbefa47ffd2bfe27e75f00401280ea0440000000000007003835c0de0690a485241b60db06d838000006f03783d037e0da04d81081b6042022036c1b6042036836dafc4fcebe00802501d4088000000000000e00706b81bc0d21490a4836c1b60db07000000de06f06d03d037e09b021036c08404406d836c08406d06db50400fc4fcebe00802501d4088000000000000e00706b81bc0d21490a4836c1b60db06d81b41c000003781bc0dc0f40df879408404206d836c08406d06d81b5ae677d697feabf4f2fdfc67736d7cac73afaf3c6ffc6df6ff766def7cf758fe06de01420d5e06de017a01420142172600a000a021d2231623160a1e13b613b613b613b609da02a2014200a000ae06de1a5e02be1fa20a5004ec04ec04ec04ec0a1e287e087a087a233b071e53bd07)) (b 597 (p77Rp32 10 565 32 0x6013301879340207d8501c270380f0502a02c03031d70f0170502009c2b6780c6a8260981a0b8ba 0x26d945f992bfe0be08208401259678208e18fdf78e3f8000000e7db68464ff01e3fc2780f01e05c0384f0be17c3580901e05c0181701610c0797931e0080100200405c359af012024b796f3ea671695807f13f9d7e008812a07581120008002000801e007835e000052a14985260db836e09181260918122000800000000060f205da042810a07501d407501d40048012042800800481c8e7f958e75e7c7f382f8ff81414780000f80100780781400384484c84c9fc8193fabe13e11fc84601946089d89d89d9fc9e31e31e4315fcef2f1e9fc6779c5ede8dff7639372f79efe97e0623f77e73e0100c007205c01001001012a1e21e21e202802812a12a12a12a0940100220221603c805205205205205202202207c1f60820820eec7cbf52edab1b7abfd6a7bd5a67fd2d5433e7a4b2ed2f56976b5714f3fc2ac04425422415404404419c6bc2d449ca4ca4c6586584ac1a84ac25419c5ac2d42ac7944ac4ac7042e80a82e86582e8659892b87f0c500505f03d0050051251a31a31a30fb0fb22522522525102102109506206202106206224406213714822206206209509509563f5c53545ffd714d517fdc938bdd41cddbea7ff05e00104110f3cf18618118618ac713cf18f1aaab6f4c) (p77Rp32 9 597 32 0x78303e0c0785820140180c06010180c280a058784c07030582d4103cf0340b0d04c1612 0xcb2f71766478e5e78f8f5e6bd2fe2cfd3ed3ffff60e3fcbf87cd8dbedf11da36fb7cf1e2b567ead3bdfc0e7f0b81c0e07178bc5e170487decf66031c72390180c06030180c2639000040600002dd6e054a2ccfc063f0980c06030b85c2e030181406030003c040308180c61f0f8100804020143e5b2d9e8f0966e0627e17439635e3cb7eaf965b))))) (b 853 (b 725 (b 661 (p77Rp32 9 629 32 0xf0058302c1406c1e0f080401c180c69030180c0884c0200838201a0d0380410118383602 0x8419019c07cffe9fc00029c03c0000000000c004008c11411406408408406408800004004032408408411010c0600a40e80a40a40840640600600018c460ef50e6b7558d8e6497fb550e648ff8e6997f187ab57af47af479d2ea1cd1ea1cd1fe01c01005e03407cbfe52197e19601005e03403601405805802e06e03603602e02e10e06c0de00c00e0bc00a02e05e00c0de010c6a1cd1ea1cd1ea1cd1ea5a873479be2ae92ffbedf668f9eeb1fe61965f3e3e28deffab32cbf347d5f02c7) (b 693 (p77Rp32 9 661 32 0x7038141a0a05c400e0503334030180440370903848171d8184c030d080201f0a06c3624 0x6707ff2ec3cd39c1e8f1ff7be3f95673e5fc7af179b7890c5fff00303f0030030030760741171171170c506208101e0e90740890ad0632070410410890810210410c308106306306363fdad19e19d35275639563dfe50eefb7bd1322fb7ae21a7e74a54f0cee26dffcfdc2c9dcef38e7473b867747a7dbc70e54bff517f8e6997f1cd32f9b8337237) (p77Rp32 9 693 32 0x707c04020f840260f0b0081e0407f3838080785844220b0903e02010401e22018582001 0x731fcc8df17ff8f69d1bcee1f1237e2579e81bfc61ff8f5edc27e00700d400101080bc809e073030c0c301d207700ba07701dc01707c4080815a0d800681f101a403c00f003c01ac0e881f407481d007d39b73dabfa7c7af35037e7f8e60df3b43390fce78de6f8cdc0df8f2f81bfccd3f187cd41c78dfe6b86f3a17))) (b 789 (b 757 (p77Rp32 10 725 32 0x8130381403c1802008018220cc201081803c080580f00c420600804c020080e0380e0901795c01 0xfcf1bef5f6646f0fd6d502c76f6ffcdc68ed4fed81ecaa2fbbe9e91989e6728aea24e3e93a72b7527479e5f7363fba8ff5719edbfe551e3179f7e3f93e6c7ff7dbdf6f7dbdded917dbd5fabfc7062601fcfffd3ff000e14fc03f80030006000c0018003030e0664081822f045e03100620337000606640cc81900320199c0a78255029e063006201a00340053c19c81a006620310063bd) (p77Rp32 8 757 32 0x706019bb69b02028503180e13a99b0302010124120112010728612a2a120406 0xd34b02041ff0e000810000081020c183020c001027407f0e000800000080000408106081000000002020009dff0e0008102040000204083040408106040013be0afff0e0808102041020408083020401df47d9efb67e78dfff0e0418002041810204080000c00102040800204eff870200081020000302041800204083020009dfff0c000033c00878010857cb241208d55554c4cc1d0e544444444c8a492c00401a0000000c08c0412f7)) (b 821 (p77Rp32 8 789 32 0xa07010901093030331d0114331a0101070717090a070801022e0324242a04c9 0x609090240b96d33d80fb1b5f1513557513b6c260001b635f0c39136e0a7f78000000002bf437c42142e01e8982e0a1613ff0303000043fe00000067e00000067e780000019740dfefc2c0c1010040408080808000000000c0800040808010) (p77Rp32 5 821 32 0x484294fce90a429084e108429725410a92108947 0x10220502be000a090a048120442081680902f08c12047e142)))) (b 981 (b 917 (b 885 (p77Rp32 6 853 32 0x20c79e84c78120c75e34728c04c0521c7049208049c07041 0xc2f04fdf00033f7c000ca860b0226027ef80018c4f04ffe00067ef8001948485816623011e0044284814141205f8200008209908) (p77Rp32 8 885 32 0x909090a0109090aaa0216160a0a1401010b0a031f0c1d0c010c0c1b0c0c080c 0xc170b85e130582e0affc1c040c0c0424241414000000001414040c14210f45504d1541382e0bf0010985017a9800009809ffc000cc047827825f00444f04c04c4f04)) (b 949 (p77Rp32 8 917 32 0x808010a24304e2909090109a2721f0b0a0a0a090924010a0a0a453f0e090a09 0x18988c13e0000002bf00000000033f04000000104100000cf80000000570b84c1607f83020408506003800000000060c181060809df8218018a08200200008200000267c00000ac0581705c160b058a2aaaa89e0b82e0aa8d908800000110915211b00000022723004c170582) (p77Rp32 8 949 32 0xb13130d0b0b0b0b080b151401150c171710120e0e092f0ecc0330240e0b100a 0x8050000a0001480a0140280500a0a615300133001170c04cc4ea800900d413c0130004c0130048156c844ac8888c0130bfff870604182060408b02182070004080000c0820a081093bfe18000018067e1800006400530b0c1304))) (b 1045 (b 1013 (p77Rp32 8 981 32 0x1611a1012929302a2a10100b41410a1e291e011313a252112213100b0b0b0b0b 0x4a95095284f807800019e79e203049307238ec921a2884b2c63e000000015f00000000afe0c0810000efc100004133f04000104c80449044e058659e41648049606c32d9e4924024b03405e0000047c20004212bc0000084000280005b8ef8638e1aed38d387bc5360b6e30f37b02e4e658908c055129ac052d4110002c000220120001400140280500a01402) (p77Rp32 7 1013 32 0x444c78c0204f8d383090c182489140288921e34526466cd8c18044e3 0x3aaa8268480005000a00bc0488809c029acd486d02fc01200a00a850cc4e0027e1000256093f04c0312f617b0bc2fc0000fc13e80007e27d00f04fa01e09405405a163af82060c085043810b1c14e)) (b 1077 (p77Rp32 7 1045 32 0x16a8c3e3469b0f4074ab4fc68a1a2c74b1506a4860302460c1830eaa 0x24152592c3608daaa0896aa262056444444602a00980a802588882aa911111100b747b511283da88933504b0c9e0001b2c6bbc2321ce738c6139ce00000038c672bf003c4f0004d7549135d044db36a434a950952a84f9e48045006cf02fc30c30c30c00000c20c308cc05044816024014014015d4130135024401884) (p77Rp32 8 1077 24 0x6061422131a131311111a1a17179b2e2e2e170d10200f0f 0xdf79a302fd0300012000148a00890000a00014000a00050008a25ffa9894090128048267ff87000408304000810208101020c080020ced4480120041b49002400506d2400900141a80602600b080a65bb521a0014002))))))
private def hot:DB:=p77PickHot 11 7 0 128 0x9a127a023e6724dd0484db83cbf04888c101966bb552909169c3b5313f8c64db271a82c8558931092044e62e9fb13dd2637a4cdac7409a6821e5df89d8fae6daab7113221841c9d6de226dbc2f6c4cd177c63ae4ce18c2ff16a2b22b0a20f42a052d4d994e99cab6e780d4592aed12e2084c5d08b0284494576751dc70b3011a1d99788e0f76e05489610a36840d40602c004acbb6f94aa3c36a14117c3ec716d2d92f807f0f0e94438c711ebf83b8dc
private def rpDB:DB:=(b 1389 (b 1229 (b 1165 (b 1133 (p77Rp32 9 1101 32 0x1314c30ab25268a10518065582a3f0cc64180e0602e180c87432191912c72b71d86c841a 0x1383ce3d21f8f04f25e12828f0e3548efce02c9b1db96f9348e3466870417461fd02354688bdcf23d8eaed1a8ceab5cb43c17461b83870c98223762d466f47b0b680465a1704070c9c55c61fd021110f750aa0f3612440323262f59de30471a3e30fe8b82039f2c1222314d9f7c01ae17be01c72c4cff9415c101c32608c76d3b955d186e0eb4d1f48f8eaed1a8d4599148609cedf955cb507e79a082eb1766c18546c1dcc123060459c3c78b78b913df2a0bc58b70bbd380b56641456ac168b440b31347079e5d82c7a8c16b2e4b3fb2189c144dad60f97295bb1ff1a30c9822f08bc144dad60f97295bb8a1767ff9e7df1155e620a1cd4a4b4b955c802b41436843f42a1dd9c1df0c028e1e18c782) (p77Rp32 9 1133 32 0x40a8110330cb1a3e940b8b1a819490951c1b5b0f05cf90d06432f63d86454290c899cd1d 0x260703414858b48ba34808c0d1a01471d60fcab351a080fa90980384de0b9c8acd51486a11250e6c49894b26e8064898a488c87a31bdf8f5340c0017c9e405126252c9b1ea42a00e1379b8801829b7428981c0c449439aa6c481e24c4a59347e4b159ab423d45088e148545a42d18d130383001c26f05cc1a41711d892873624c4a59357a77a41c30536e880c50ed6ae05028d8cd060908894b26909e80efd60a384de0b9c738e5a038f9860b410bf8829ad66828237063851cb8ed1bb94209348fd168ff0a3b1c385410904720c7163977428e291da377284161468767c3e428e721112964dd01df14102150c1cd2138f700709bcdc4627d00c8f534001a7079478c30494451268d3544252c9a28981c0d0439a4d721a0bd2fc144d2c5f8d1561868d4649505e17202d9a94170ccadc96082de85064738e5c51ae29b4749a0eac72e3455bd0e005e6e3b33cd5bb8e75bd0a5c71c0c100e7c7043368f5051bf1c31b21ecb1171a70ee18505d44464421c17461b83870c98223762d466f47b0b6c6dc6788bb739b3efc698e002f0aa0f2c30f451236632635da9f291a3e30fe8b82039f2c12222ee31445db9cd9f7e34dc)) (b 1197 (p77Rp32 9 1165 32 0x71138c6290d9247a28300608a580c1c432250d05c302a0e1f862431f070314d9d2792844 0x104763820cee294c8e47a40e36329f881869a51db1ce39b2af2aac9aafb0fecf4a8c7eaeb9a0ffd1fbf69e95194f9aa20a342a6070348889ff1fb0a511449894860a0e68f95e4136cd180006e243050a84e3ddbcfd4fde51f785c4e8c8edce0280326726a2c74614374a1525728244547a31b24776701743e33e5f43e1181a5298d00a0c32f8ba05ca065f9c38273a0b772817e2941498911b1509d3c928524e44d7e6c5479f257e525a2d0522265668592992b139abae94447a31b2349391151fdf31b0dd4c9285dc9c058e42338d971c5a0a4842a47d9a394706001aee21da4d25b5b6a465c4559a9c6d19e85f5c35d868094238ed1bb9437d641cd37b64718b6cf37f0c60165c98df1992c769260e880076467ad6da568006408386656e4b0416f43239c73629c5a475d9e870d1088e8d36e43403246d8bc3a0b098d4d177400fe05b3c62c69510306) (p77Rp32 9 1197 32 0xcc283e467d0609d863d308525a2519851050b864f8b23930d4b810c95c569e118fe483e 0xe7a7414e271aa3449f270e74c0bb3cc488374c9901b248c5d0a38a25110d1a0114154c8b7912c0e0e63c81f1d8419b370790b5fb4dd0c142898f7c76170d4c0e066c98d6575e9de907181a3402dc64967870a0b8644b0a041d9e62c688a253905037d100380468d15f795403c894f5fb4dddc70d12964d5e9de9070c98934024eb281898798141a108cc2ce9819e34491c102880df291a3fa1014a0e0c9c4e3541614e11474a98314ee985dc5e9de907181a17f104e6f860a7509d49bfb818283421dc31f854028adb438aa9b33b8d209b7a0c9218bba1529a006854de18287024e555ca979943a1c93f7947743d66a57c8d10a111d254f64ae15f68dde1713a3678f38163b460b8d76f6470e223dd0692f7d9ec46f6325b65bc5a5ae59dff5c26f05ce99186069c3654c0a391c68ab7a923aeca1791a576a616d2fee36f38402c8e8c80e317428e2894452c7a019226346804a5d744da63b4616f901ba147148edd22098fd0a34432bcb1cb3d3111c7bb7b2387414b4beebb0e338db39be226d31d8b7c7fe131a85485bfeb84de0b9a30c0d1a386ca9814bbc4d82b2f4ef0b8c7ec7a9a4b291690b3491312a57c706584403a56c5a57661186069c3654c090f58f88607eb1f14090c100e1b827375394f64d5e9de9071cbfc38f7617c8ff90c263594b0a90b46340682709953bc173723f63d4d244e5645))) (b 1293 (b 1261 (p77Rp32 9 1229 32 0x14376b25c47c38342e5106848e83ca6032195a065e49a110d87e29148747ca91e8a51a60 0x6d2141828276fca3632f3750a9d514d144c0e06089b190349cb201802001a9c15e719fc309b1d04e9ce79b3e2ce8b4193cdd8a68ccbb4ce6b940cba42e8a260703044d8c81a4e58c01000d45d1ae8a0d2008271a6ff011511361a033502d23675a88ba14d141a40103e735ca064c9e6edd2174c85a0d9c665da49c572eb48445fddf85068d13038081821b8473a0b797a57643049c7849ce201559c36452e02007671a102c189c142714e02954120dc3c1538e98265097c44497600ddb6695b0617096c80705043f8080068b18996081933e40d834205937fdc30546ceb2106a2834687099e4018040c11d5dc30548d5f5c0bc58f05a5d01a8b4191c84be9a304d68c0c6000d260701030427d0f1829c2ef7f59ad2ed4e3a355d814387179817672e02005c55b201c0c1a102c666c66a52f5c1d7181fa6bc21b8a07060080069083b04380fabb8aa6ae6b45d9ab0aeecd51050d55c3180a84a7eb8c0fc27d38ed0a67c6bb860aa68c69d33a5cfe7d44c274c120401284be2224bbfc28348cafc9814d147141a66820675092bf26197408017a451cc246068fb98d850f95e124d8cab03932c1030e0a) (p77Rp32 9 1261 32 0x1d1facc2d0ca21623e0b994342d2a081a219608bc6ab14cbe05c8d95b6503018ba606c45 0x3abb8aa81462586eaee4ef9640dbaa150cfc2240b04183691325f284c7a83c225a6a8bbbf28368242894c4a5944946405fdd011ea081a72c6031d4c5340800892851c5259f60942218275f360ba30f6a9e7a822c0c75d6e55f35f54aea3a81be886670aabe7cd5105129823d41030c0a01001c2703e09412e8f0343715c829e7210862fee8009d209dc54550195053bc313a4104b64201808027fc62e868991c10e038ba100cf1bc2e3313f239628e291cefe3d49ea0939630040034ae8fe80a2fc0db922d84033c256f0b88a3f8f527a824e58c01000d29e15d35d50c13f782464a53c0b288931de10e53141210ee8587b57567c430201878012f0872100c004b281b742c3da3de1418083c28865b0b63d3db3d6f04ee40dc5058347c8108a8d5afcb93d3fc28981c2004a0dd01449438a09c8dac7a26ca26827945068f8d00a115140fdba32ce23fcc2348f3944d943bc13b903714160a7f1f422a3fccf3d04f18d20260708012841d210e6eca47fa795e09dc81b8a0b050fa115028690130384009418e46d63c2913662b20347c680508a8a077236b32d85b1ed889b28b78277206e282c0a9e1fe141a3e4084544c0e100250736e8c738903308ce3cfeb02ee5136512f04ee40dc5059fc28347c8108a8981c2004a0f66e67b406733b6749d3bab510348021fc28048501a89a6ff010bca066735d210e7446)) (b 1325 (p77Rp32 9 1293 32 0x4f061ec3aca08cc2c6590a886221197a9b29889e5de928944df421449a04232190861228 0x49ff8339cf0bd9eeca1a90d2922f31674c0bb39ff1ba05d92e63126cedb0063034b955cb4ec8cf54a62d4a349f6c351c5c1091580cd74462c61b83ad0b512bc24ccdcc0bb38cbce4f839cd30b68241b9c4d284320e50c5ccb8c49b526b352be468bd413b6c01d72d527db0c010003516a3da4b0ff7c248a7bf68250591253c131f28522ea548b492edadb4acd4e378d1568cf5486302fe04a4a107906912a13538da36345580523d2285384de0b9a34dd88d2da26dc784322763d4006aa3fa410fda3de181c4e8dbcfb8bf802e9aea86110890410308fc3e5ce4ca7f69286cfa1150782a8ecb6420534526c5ea0a72c600801ca066628e68cc1a2972982f2f5084c920974100cd4ad01e3d422e4e893e6cd66434629a29362eda0193969000f4465799f42a8799a3783f1c66b32728191a37a8206d0a350c9cb020083598ee182a7261b52b393a2263820f421dd0a68a19e9fd32799a84299fa4a1b3e84546ca197a829cb83598ee182a0200060a6babb8aa81e876895ea0818625aea8540a8c4fa1ba49f9fc1ea2da2f66b326c2d908a27a237a82069cb020018baa15843743e8454736248a19456d09f3749eff808e486610f5040c3dfc04013cd4ad422e4e894538945aed15b427cdd27bfe0239219843d41030f7f01004f352b4d51508b93a251485373f412703e46da09086e82886a10f5040c3dfc04007c9249e2890000944af5040c705ce9042a0eea88687685449ff18a19a1f12068205070890410308fc3e5ce4ca7f69286cfa11507a8068568642a85dea0a72c60080019b90c11f0304) (b 1357 (p77Rp32 9 1325 32 0x3cb10325e14aa482320c13c5219c2ac22c9a16589209a0dd98a0dd30070d91979248dbaa 0x1b37492ffe9944103072ea4cc07090cec6a27e2426c45fea545a30fe810c0b820180801587090e15a8f2816925ffd32882060b49d68c13374c830504e46da0908ae82888693e40100c614163c48904c0094d1a854d904ee181bf2a1c72ea244934e02f3cca20b217044d8cc113c413b8a84f9e701428ebf890d00c17f881891fa7f8e11ca712e080076b96a7d1682f269191106d6da566a71bc68aba6376467a0aa7b2448a7d9b252225cd217668e11ca716a2e0806480024040a4e9bfd19f5b0c8665a73173485c8a99fe899426a894a38470102a9c5a8b82019200091dda566a71b46d6a79a77c68aba63767a24480042621f188df13e23addac91e5ea10a605d9f38d971e9d65a2070629cc5a0bc9a464475b6959a9c6f1a2ae98dd919e81920025f6412c94a9c5a8b8212000896cd9890701908495bf1a75c1a691ca716a2e080648002417f3fa71b21533b838d8adfe229112d9a810e82536c248c5ab35367b548adb4cbb5bc68e37388b8d3d35af315913470bf83451200851f6c708e3f2911bde5a73173485d4088f96c89948129a57045fe99639520007090196896ce99fe81099406c71148af5c6cc2896cc28f5fe81099406cc5c548ba525e14dda2c26d4ba2d048c2e34c234aedb006d262c6d03955cb45c1090000c494b6e781f2c97b768b09b5913339cf0bd9eec99ca1f6122952f8b412d234888331e47f6dda2c3cc79e4472b1b345354ba486c77e35e74e065e33a5e51b38d9ec2a12df9476476cd875df8d79d38e97946ce6a8a96749b3472e4d64ce50fb1185a082a4bc69728f9db600eb9686008006891c364441aa) (p77Rp32 9 1357 32 0x97960622a5cb34eb3d42a5442c6782843d720ca4ac2b73086a8818c95c830c712a457a2b 0x78b5ceaeab5420c9b2b4c994155ab2c1ab5d405401361fab1472b0d7745a374c0912001c02a092e426c45fc8010c090e09cdb4d59a8762410a53c02090ec78b5d42c8999b69ab3761f9c2b3dc566a8829acce93893b0fc93208fce8a289efd69063cb5f026c173544a04ce014a4477e74494454a1261e2d7503aba2e12a138f217bc2511253fb4f55ce63379935544fc3cbd421324a26e36508be525f562aee8524084303cc071f77a3d912fa79aab1c2892b0ceca64c9fea02a02d187f45c100c086048900084d7042a0ea360fddcc10b820197745a374c028900803abb860aab04695ebfe2a5efaafc92e426c45fc1361f87060e2af57745a374c0900801c0299ef683e448332c7dccfb7d1ec893cd4ad422f9488d4cd5d8556f5084c93b8d42382b6d0eece2ab9d6d572412d354494a605c10d4ac1429e312ec2e4e8956acd664d80c4804013429720a195085a0b75d1c258b646219cb6c790b660e8b20955f3108a91ec83cc0e116d55755353e307d08a9b1566e2a64d80d508535a406038480400fd3544e015379e6523d92da11662ac6aaeaa4e938bf480c008001a513922614163d55f55355bb1284d479b056eb4133c449bb9bc96c8c315980c09821f422a246c0dfe16dd55d5490183038403505ba120100384161b905132f72c365eab32adec2e5b65b230d05ba087d08a82930d23c917f8116dc0cc392d54ee954248749c5fa406004000d546e14c4bbdcb0daccab7b0b96db416e82700e4b17bb5cb23316c9004030c1f422a0a4c348f249985b01004a3a550921d4d5fb905e44b6420326cd8a9dfcaa1246070806b6a9f183e845402005b940cbf487615c64c9b1c1a0b7d382019200080c0e8910e4582cc8a6c82d187f4097c5c100c61417303c480400e0ac446f653484))))) (b 1517 (b 1453 (b 1421 (p77Rp32 10 1389 32 0xc8dd98f42115998796191f4f10850153819108d60b513424490ac890f8b753824968a11487b62869 0x14ed4bd47d4b51354cd4c5cd5df5e7dec54dd495e85ebdccd4a5e6dea5de549de75eb54e60cd48cc9b055739484b6eaaec14fa11514d5ddc6bda0b75d1e66a10abadc1ab53a58dac04e987ec5f10b6462d87ab5f8870b8201981f80800801218c170904dff11bda97bb10bdbb59d8ab416ed4215759b62582d8197a9f422a3a55096df0334b0a4d80b835696c8c5b0f56bae7143180e17040330103f12000163ec5e7d66e1f5865f5e0ad5de1bec3d3ac26096c1e20ec45e9559de85ebd50b6ec4c61d595c15f560a411d2a8653819a58b6462dab5d738a18c070b820198081f89008f84f798038ad209381c35c36be09f0009ef32a117cc16c3dc3cbd1bd9aceb9fc4882411ba550ca586bd3aa16df0334b16c8c5b56bae7143180e17040330103f12011f0009ef355ecde8e08d58e0bd8a58b55d61e55c61ddf0e52c1cb6e1ae1b5d272c2d50b646282e61ae590f84f79813819a5ab5d738a18c070b820198081f80890031f66f47046ac705ec52c5aaeb0f2ae30eef8760e5b6d6e36ee8ad230eacae0afab05328a85b23141730d72c87c27bcc09c0cd2d5aeb9c50c60385c100cc040fc044801aeadadd7059f627080648002004863037d8bcfacdc3eb0cab784035b27012b5c41ab6ca3312100243181f422a00335e410e83ae6adb12b272e0d5afd062a5674c0e100d6c0400a8cc4840090c60b87c27bccdd7fbcc8f57eafb888bfba529ed45d421575db022e57dbfad44fc424f1180e1704033010561c31201004525dd02aa149543d642e081a52be6bdd3abbce1c5cc9b19df88c070b820198082b0e189008017b13096c808272ebcc96562ebd479816d99012bc45388c070b820198082b0e18900800e21fd9dce9de503291ec908b308b2096c36389c460385cc0415870c48710fecef5e2100c0400e45364e06696495aa11e22c1329a426630730d2e1877b3ee62e39c2e108326c3babb862a360fca86c4d7900e24004da9812574d738407cba3f838899360327385ded7b28b1a4c08cd6dea5da9c746af513f10939c3854a866104c15bb0c64d85c100c90015c240491ecc72cee1ce177b5eca176a71d1abcda9c38bd71b1f8c5f9342b056fb3bb9cd30b6cbd8e5c73cd3e92a8b20afb46b578babb59b3b6c01cd78e3498b1b40e557170403005708b46ea42d523e46898127538bc465eb8492666b7c5a30dc1ef994411e85ccf9b355b0c541301c5c2422bed1aaa2c95cb55ba6038fc48e0146e70aac08d6884569a82ac593320256cf02856dd4214d6ab565b3599360356bd64ec3f5628e561aee8b46e9824001238055163499e5dbec188010c3309258b) (p77Rp32 10 1421 32 0x9075576066998d5654e0a2fb29418744252c4555ac644882a5a905830be6f1dd2743d244691315e 0x1678207c87f6fa3da79aa845f291bd50451158c84a84e3c85f5a64dc083a34e312ec2e4ecd798cde8864d8d4ad6a20d666a158a60396a6c0415bb0c4890011d5bb508adb43bb38aae75b55c8d8a0d91209e2252a0e8c4b352b0a78c4bb0d44fc3cbd421324ee508b93a25a8b35993671183b9821704033010561c31201000d69517f0f2e9439b50855d76cb9c4385c1039e4ca3624c6081f26188e63992d26c29227aeb6dcacdb4d69e64d80cc0415bb0c4890015fe7b3f4491eb47b49857c4acd08ad326b31b4dadba842aeb66b326c06d21117f7ad75cb41ac5301cb2f6020add862448009fd6bcea89a84bd4bcdacac2be2285a88bd5a83a8021b57cd6bae5a0d62980e301056ec312244a5a5d97804368e3d67e115a64cfced72b5a0864d80cc9c0a1693a4222fef5aeb968358a603965ec0415bb0c48900115a6a09c7425195ab50d8117b179f51db455a1887747e76ff875e051b7a17af78f517515b436ad59579b7a950951379d7ad50b5117ab507366f558d906b95ad6417f66b50d21117f7ad7ac51c60200430326c5cb41c4add866050806ad326244800b2f11bfa1ef76f7af7f02600e0d5b5bab4e9c6048a0090c85f6d016175a18872d304748751eb3f7e765d2ed88558711b1c43034eb3dad326b3108adba842aeb66b326c06b39b3350ac5301cb2f6020add86244800ba22932238711df9d125114987981615f12b342361c4ecece8c9b11c2ac89424c3c5fec1a1047981585592b4c9acc4e93acdc22a10abadbfcdb325a6cd5c4cc9b019c2ccd42b14c0718082b76189122cbc02526b9587499adc6de7183cc0d4099c2e330b042e14e3a613266466b6f5a89f8849ac5301cb2f60add24200886326c0648007a02ea266c439c2e330b042e14e3a6137132664085c6ad70adba842aeb66b326c06969cce050ac5301cb2f6020add862448009b3555f04b596d44fc3cbd4215759b580f1183b9821704033010561c301000d12397bb11bdab10bdba72cbc4cbdcb0d8d8e217ab416e82582ba550d95ac0b319365928a496c8c0f591d94db593d8dbfaf1180e1704033010561c312011f00422a580e9062afecc410c607512b272c0e100d6c040048a87c27bcca58b10ab0664d8afad05be9caf68af037f8b0ee903364a74c3e5b2316436c363887d08a964f637602febc460385c100cc0415870c4804016e1b2c72c52e56b71b79c1bf155ce94749865d111d2713326cb25171702d918b6b1d4e3aaf1a89f8797a842aeb36e2301c2e08066020ac386240200c6758e9d578d91d908d8e20f16db971170430012122d256bcff2a84591a8ae93f3108a91ec83c6d5e210749d63e748d45749f1e9865d36b1d2e082af3326c1e3694111d222abd224b6dc90fea2fe1e5cdaa10abac7351059262bf6dac65ab6c06b5d738a18c070b820198081f89008024)) (b 1485 (p77Rp32 10 1453 32 0x6982a121a6060265801838ca460818849400e0cc280351381e3c82e079b81303e0bdb7460652d020 0x5454b97cb8b8da30c282dcb35cbc45ca8e000cce3360f935faf315bab4c8ad8cd9638fdf0aeb75876b6d5c99437103728620081e574b6ab6e1824c43e054f31c2bcc43dc8bb7b23a31e9a72f83398bd8aeb75875913115c7cf5bcb7388b8d38c4a1dc6ad5bbb710372a2742b2f31295bae4420e146081e55189c053845e45a1f67142c928171645702557122badd61d70fe4d22eb3e0ce73c2f76f2b4dc40dcabcc4a56eb91083851820791f6a70158cfff7869da4d91d1864cff57988fb6a9ff4456f065412c89ae0549688e54fee4ad798add6e16e05bb445db9c58798d8fb83d06490c69fca7c56773d53ebaa9aa2b226695e61619330a1cb945943f40e5e621176e7364052b75c8841c28c103c9fab380a22e235a7d9dce3f0fcd96cfa66a8a95e60f9d51a24fb98dadf64341da374283191d1b0a31f88872e51650dff4456f05cd798862dfcd14add654db881b9440f0680b6db98feedf64195d91d19b881b970a30ff5da4d008f88adee4ad798861ff4456dd6f0654103840f21fbcfb54b221045e5ddecfb98e35dbd91d19b881b943840e65798add460f0d0095a5d5bb4584e54882a4ccf7650c45db9cd9f67d8fe378d1568cd42db9e14607522a0081e1114b1b214f350bafb225f333af5af6c6cf4538970403065228b4924000bfb12f5b5b31c313976da25302ee87ceca391209bfeb85de6f0b8babf43e523b4b199920ea20c4b352b55fdb4fc484d8db28bfdaaf117040e300b46e98240003561c35b1925bd79d8df0c1c5b3db28fbd52b7c702e2e0342a6469b8a05e5ae7a835eca473cd3e92c793562db0b58b39b8eb548adb4cbb5bf0b7dcb4e65ae84036f0b8d63df5abdaa8e300b46e9856ec31224005514a3b91cbfa1390b77b1999336d35afb50c40b3bd4adf5628b1c3adb6cd62408371437744634705ce54138e85812f8ac0d94c996c6fad6d9753a666d654194412d5cbab15811b3410e03) (p77Rp32 9 1485 32 0x2c778d47bbd4cb39a1ea08272fea74b6ec450d2a45bca65065a423346f322bdb9cea811a 0xa0cb299ca43e4510040f09984376ad32d1e5cbd59ed78e09ef68279321a336f41c967f9bcf1474a22bc73e84542a31b2c42bd1bb376bc15e62921658000c14404c0e10023c8ece8119d1a4384262f4c78500a38bdba32ce23ed02308708011f422a471b406b66b374e749d3bad064379f39f4dd82effc292fa5880981d382dc50207888c9264346ed782bcc5242cb004011d44eccebd3760bbcbe96202607014e0b714081e22324a15e6dd9990d1bb5e0af312f48b2c3f474148d0145c2d9b1f422a34195bf68a7be2c44ddba42e850a69518d965d9bb5e0af312f48b2c3f060a260701475dcc85e5a0081e572dda959c9d10cb67d5d210c7af0f619acc868c2853df1620534a8c6cb2ecddaf0579897a45961f83051013038400a38f2ee6f26ba3e074d9f1621c8a35a0c7de07af0e61a959c9d12f159acc868c2851d288af1cfa1150a8c6cb2ecddaf0579897a45961f83051013038400a38f329b430e03e46d686ed063ef03d787301428e94445463659766ed782bcc4bd22cb0fc182880981c20051c7915014598ab418fbc2511051f422a1518d962f31490b2c00060a1a260708011e3b1e6841f2cf6f46e321a018805821767d0ffb74622b79b81577ec9a2878bcc47d08a8a5242cb0051c0127a2832c7fd7291440103c8f30f98019e72142bb3bbd115bcdc5e623e845452921658028e0083e5d3e58d7db8a05f6eeeec455738da63ee8d798851f1622eceee642ede52c604564859600130380a3af3710040f27bf6c8e896eeace22341b9c05f1622ecc3840f338556ed45c6e8c0803faeaeb6391944550639a24a7a30b8b26dd6c1b9c5d4dd88aae70c4cb98d2e57438e8bab39baad08be4c7af314a58c055d288ade6e5d3d72d29490b2c0026070801471e5d75f0b6726bcc5242cb0013761c20287939ae5032e90ba6804aee19c0aea57988e09ceead014a52c60456485960013038400a38f2f3717a38a3a987c88b2c400c7f0a26070801471990b44ef8ccb63cebb31d3760bb850a3a51118ef83e468c46f0b8dd2860a4be962026074e0b714081e22324990d1bb2f31490b2c0100475fa277c665b1e73cc8676675d98fc1f2346229bb05dff8525f4b101303a705b8a040f111924c868ddae8d798a48596008023aacaabf68d216a4981db8406bcc430802079242cb0051c00aedc7de70806e76e851c51288a56c6972aba9bb11b4291d6ae7dd8a1b881b95798860314add530380a3ae650040f288f7b9d429179e7df367c5880e52c68aba49765e62b7518d6da56b77286e206e540103c028eb9986159e7df367c588a49765e6218d6da56b77b9b286e206e5400c028eb9900115b75bc195040e103c8a56c6972abb40314930388901e3f69bb16919d8a1b881b95798add4600a3ae650040f1f))) (b 1581 (b 1549 (p77Rp32 9 1517 32 0xc21afc1922f59d41813060f4351a061181a9ad5ae4191c0806a217c066042cd8b56dc18 0xc5d702a89f8909b1346e28103c1c12921658003f045a09ec5bc575bade12af6cb2f65003b04c8904c71074596110c9c867b325a4625d85b8a040f1f291a9584aff6fe6782e701423a04abc28c08121e8108ef6d2a507511a95b035a09ecc9c85d64a05ceef6451abea30b00ea8b381a6456da5e31e0c575bac3902ccd41b8a040f0722859604aff6fe6fc0ba02a97892a74e8511e5c6ad707fb73b111d2c0726c095012c056995aab3a0a80a4ca543ab4782c01c48535cd21117f784f711c87f52fa0cea53c3f68b88a85ff93090b578f058d96060a20260708015fd8b2c0e091e15211558a14497f1658c212022abe51a7bf742bf56bbbd973169915b6978c15d6eb3614913d7c5880e103c7a80d1fc2fcce0c62c30ceda09f5aece93a6e66f466510fddb8a1da6fa44a5f4b0d24859600130384008f2384fbf338318b0cc8bf16827f69915b697c28c9bd1992c443f74215d6eb0e407f5b33506e28103cac51c8a1658129739be05a4df7d05f6890bd1a1a70738e8d04d3c4859b208541e66d04fa58d777ce29e24f8a981d7ca897c6dc502078ed269242cb0040030d74f320af0c766bfc1c46a477956473104a4803abb83050d0aa52c5961c2d30384008f1ca8fdc4995c4c92893aedc5058857befda29f0b7376e90ba6cf8b101c207829a29773217ba697b376779e7d08a864346ecbcc5242cb00401782351d6e89ed279bd93e84542a31b2c5e62921658000c14344c0e10023c627b5a09e5e2f6d12f5ef66f3c51d288af1cfa1150a8c6cb10af46ecddaf05798a485960003051013038400a38f27a14782) (p77Rp32 9 1549 32 0x751349b670ce26eb6d1a606fa1a430a44198bc964331210f4e93a8711e5e4650c94432ed 0x349645904b1445a5535f2715fc99f69b15459c8c65dd6c64c10a2f9f856e82d262c6d377e6e3a369b66516369354d7f51ac76bee2ee2310230ad26c8e316a8b4ccdaeb6bf6b26e0f07328596a0097cb986a54709444a93644d142c24511f87c80a6aa69d54915626bedb3db57fa7861db9cdacb313090b461fd17040c1e19df9b8ec068b3bba820d5f5a5836cd60340617cfc4d8442199f1b0ec5573a71bcc60eb01a0171ab5c0b4412d6722056a2602e0e5989b0cd4a2880486b0bce312c53e5d5ae090eeea096960dfeb8cba9c7493a5c10fcf87a3d892cc4d86788f87f9102adb2a4307580d011440243585f2d729360825582ceb37713d808667c6c3b5cc45741833a625c43b59c42b96626c33c4177504b4b06ffc88156d9ac0680528a20121ac2f9ed1ad295dba8ad4da1840c1a716ac08b7fb9439b83569d312e21dace215cb313619e440ab6cd60340294510090d617cb0af28142429361ea83b1906198f096403406179dfb7f129e04b0591c83e3c89526aacb220554a49ac70e50998eb9ed659898485a30feaf8b82060dbfe03459ddd4130cdbbed2c1b66b01a01e346b0be99d66ee2701a2ceeea096b2cc746a65c10307b070e2eb986e54a93556961867644d9102adb3580d00a51440243585f3d5dc352a549b2268a12c826a59c05696186310437f443e4c34098d156db3adb4ad4e22d056eef45c1030758240d0185eefcb04360f16c8e6f7644c808cd9e6fe59adb4ad6ee19142cb0240585be4d238d156f4ed85634e2ab9c29ee62d322b6d2f182badd66c29227af8b101c20797e4737bb292118b6cf37f69915b19b62f3415d6370e82d6da56b770c1292165800f2691c68ab76467a86b185b64987236b782771e6ad5c4bb14d21117f7c29c256827b16582c73b1240bf371da8bec154c0e103c7f5bd9c1702c0fbfdbf9aa811e51ee16de09dc5960b050f8d211513305c7b09eff438404808f188565820792c246982e052911e3ce46cdda35c8093a42ee11cb3c13b8b2c160a2660bdfeef0b8e0d9a0708011e33991c70851be8307c38400848a8ee74166473c1d46d0e100212223a9d0598c651b65b06680c56412edc1e09dc5960b050d130384305eff408f0499)) (b 1613 (p77Rp32 10 1581 32 0x6d8a15b4492846e2093e4a8588ca5145418574181f4651148915442398ef2598b314293b10d805ee 0x309e26cc659b255a0dbdc54cb25e6a8a412ec53fd259e09dcb10a6b6e0a324f22c480050fa1150d1300b23dc029fb030c6203842dac6aec9a3466e2597d92615802925705001000da99168ebd313c1b1e2b19064782774214984bb2ce096344cc8f700a14ff49adb828c93c8bc01202000e10b6b1a3e84549fe52636dc1422352b11125ff0a3350aa6b50aff700006afeee0a322c491bebc8b1292b82800c171a02c8d2ea2602e0e540e1bb522afeee0a322c48df4c35aad87ec51b4b08c181969cc2c966266404a616d18b4441522b8280a12c01a1c2ac8338c898bd30deab6029fb02054c9b14a2ae0a04868725a7331f721721f0c622d2c230605e1288b20e0ab17f216e0a111a95b20c98592b5529aa22b756b245519167b1ec81784a7e7d00c8ac7f6626e87fd70bbccc6f1c3188f43a3221a5591aa1a64b828c512ac831a319704b4b07e1248801cac8c181700ac0ee2ab20433dbedbf3e80d1863f42c95ab29a440560cbe3ea9454d5115bab61eb30f640e6378e1f8a7d9130963bfd0263adc14357d4217a638d5377e39e18c4628da58460c08d0e3805607b94f1fea865f1f55a1cc2b0010ae5989ae0a31cf0c623146d2c04922006872b230605ddcdc82c378f70e6e135441580572cc4d8f210eea08dff02a64d8a51570518e786310358a369602491003959183032d7ae41700a48726ad1811c3d50b8281ec0123781b25c144d510509753809c171129df6fa1a84af879aa9a60998de3e98e354ddf15705024547444db549b2268ab8281226c352d03864c10587f44ed6e565104924810acb4b0d46e287db4a7122ac6b757e8f69ea11632e94fec08e42849b754ddf144482a1580243438713d6961183038d38ceccb4e660991253b7147b4f0560093e2c4076a21e423431a04a94af784a224a7f69e024cc65904a38006402cc28c15d6ebab9cc9690ac0120e14f1897616e28d4c61e8727a618d0255958b20f608b4256e01bf3a51894003200438056029b64f042b04e8c8939db9594412c8994a286873147d2d2c230605f6f17fda782b0049984b0e63c85ef0944494fed3c91015957398de3e8c93b8d96960158034382518302ec258731e42f784a183ab9382d16626197a61ac512a7041d32721429e1a7cc6f1f439b2241316193042844757e87ca4c336a56c5bc3188b4b06d9ac0680c2f12d670bafc1f1d84625bfcb8538e8d4f61730de054c9b3164a9526c8984b14fe2abd1bdc6b146d2c1b654a485a30fe812fb0ccb82060eb01a030be5a73313f3) (b 1645 (p77Rp32 10 1613 32 0x74488449d23301c338b936562624263d41a301181608c061a96a0ce0a81e078208c5e65f01870418 0x27661e7573f81d1a997046c2e61b8cb8231ff9342c0ab9c87ce6b91523e3aad7294924560966395638d52d723d413778d1e08628ea3758aee6ae1c7b63a38c5b49e5572d0b1b4d8baf26a1b293972452fe34b955dd88d84c6a6825296b5c8316d634e132a6f40599779b8ed9a6e4e6b940d9118ef831f8c5f9342860a430994cddba42ec8191b4668cde8ccd30b69fbb714094be96081a490026015b5df2ad523e468f20c0d665df98e67b9ce66894be96085b59a4901005f2ad523e468f20c0d2b998a7854068b5c676749d37348f91a2252fa58216d6b5c86924040034b5c541c51c71543444dbaa5ae46ef288a2acc9cbb6e5124aa9b2570afb46cde8cc962d454003206a5b3d23e468f266389662ad28597f0910158cc08e8a51644c7094a9e458e2ddec95c2bed1ab986b54b548f91a3c834398a36961183022534ecc36efceae7f03a3532e4810acd85cc371970463f18baa815739528a12c51d42ccc17f5a616dcb7f26855aa47c8d1e4a270ba4b9c3cc797b97eddf4c2da7eedc54a865137a33349000c80111425e0b4f91a3c8cc27e40592b45f8d23e468d30b69fbb7045c140915638d52d72377a9cff965bb91fc9fbca3e5cf6233d6f0b895051d19126dd5377c50b0d2e5572d723b093bcebabbe78051d1ad720913fce5a9fb851d1911526dd52d72377c5091dd0b905a6d996999f6d2c058da4c8cc8d69c460411c6d19beec89a5849bde5a7332c7501a01605b2bfc9a471a2addb5b695adddeb2b42b02b8972d99c0f6ea88d70c622c89a03459ddd412d2c26a88694a9c460750184a54d2201605b2bfc9a471a2addb5b695adddeb2b42b02d91b64737d6462f800640704669915b69771f8c15d6370e8212532aee0a0484ca9c8b0b29f2942b246fec3dfb4053653ae2a64e42532d096a4d000c80d7b09f7e6e3b5084ac23671570517d926fce109b853544a0d322b6d2f18f2391943807545829ef8b119461da991615802593391fc5015194fb8a99390e4f93341b2a12b08d9cd649d14561ea85c14090a40032034c8adb4bbc8e01d5160a7be2c40f070560426e1466a645e4650e4ce47e34ba58e4f9316613c2532cf02834c8adb4bc60aeb75876a390a12b08d9e45c55c14091938ae4ee49cd51056064ce47cd528f05bf680a6f08a7726da0a852cc9aa8c6cb1095846ce6b24e883052001901e1299662b8142e0a1a6456da5e30575bac3b5322c2b004b26723eeacc782) (p77Rp32 9 1645 16 0x2306424170a1c83219197503b5d6d085a61a 0x9216cf7cf1cf5ced1ac679859e616b3bc2b3bc2b736efb4b0d4068058168a12ced331675857b3a42b0d4b40ece717d5931ce3aaf0bf39eb79d00c933943ec460a92f1a576286ed693ca16369b175d416136765ae5ae4ce50652b736ef1a129531930448805816ce1bf6d89b85a7ee0cfb5f8f5472cfae50d49a4f2ab96858da6c5d793526a882ac89849a5798685873ab9c201a0162988a497fc28c80068202cbb6e515d6377acdf223a35ae444cdd0acd9125be5246887c9ad02001acdb282254f64ae5a15f68ddad671fe4be7e12700a5e2950c2))))))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 181 118 920 7 560=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zv zPay:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h27:(zb<=zi))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h32:(zs>=0))(h33:input51 za zb zi zk zm)(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h39:input52 zR za zb zk)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h60:(((zP+zd)%2)=0))(h61:input30 zP zR zg zh zi zm ztheta)(h62:input31 zP zd zg zg1)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h70:input27 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h72:input35 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h75:input37 zP zd zf zy zyy zzd)(h76:input38 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h81:input43 zP zT zd zl zo zphi zyy zzd)(h82:input44 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h84:input46 zP zR zd zg zg1 zl zo zphi)(h85:input53 zP zR zd zg zg1 zl zo zphi)(h86:input47 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h90:(((zx+zU)%2)=0))(h91:(((zg-zyy)-((zg-zyy)%2))<=zv))(h92:((((zg-zyy)-zZ)-(zx%2))<=zv))(h93:((((((zg-zyy)-zZ)+zY)-zx)-(zY%2))<=zv))(h94:(((zR-zT)%32)=0))(h95:(((zR-zT)-((zR-zT)%64))<=zPay))(h96:((zg1%16)=0))(h97:((zzd%16)=0))(h98:input63 zP zR za zb zd zi zk zl zo zs zv zyy zz)(h102:input64 zR za zb zd zi zk zl zo zs zv zyy zz)(h103:input68 zP zR za zb zd zi zk zl zs zv zyy zz)(h105:input65 zP zR za zb zd zi zk zl zs zv zyy zz)(h106:input66 zP zR za zb zd zi zk zl zo zs zv zyy zz)(h107:input67 zH zP zR za zb zd zi zk zl zo zs zv zyy zz)(h108:((((((((((3*zk)-(4*zs))+(3*za))+(3*zd))-(3*zz))+(14*zi))+(3*zP))+(2*zT))+(1*zPay))>=0))
 :0<=(((((((((((((0+(52*zk))+((-70)*zs))+(25*za))+(35*zd))+(8*zo))+((-25)*zz))+(206*zi))+((-25)*zb))+(2*zyy))+(49*zP))+(32*zT))+(1*zv))+(16*zPay)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zg-zyy)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=(zY/2)
 let zd30:ℤ:=((zR-zT)/32)
 let zd31:ℤ:=((zR-zT)/64)
 let zd32:ℤ:=(zg1/16)
 let zd33:ℤ:=(zzd/16)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 9 0 342 atI).symm clauses derDB thDB hot rpDB 181 118 920 7 560 cK (b 33 (b 16 (b 8 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (l zh)))) (b 12 (b 10 (b 9 (l zo) (l zy)) (b 11 (l ztheta) (l zg))) (b 14 (b 13 (l zk) (l zd2)) (b 15 (l zl) (l zm3))))) (b 24 (b 20 (b 18 (b 17 (l zf) (l zzd)) (b 19 (l zd) (l zQ))) (b 22 (b 21 (l zg1) (l zR)) (b 23 (l zm4) (l zpi)))) (b 28 (b 26 (b 25 (l zm5) (l zm6)) (b 27 (l zT) (l zs))) (b 30 (b 29 (l zm7) (l zm8)) (b 31 (l zb) (b 32 (l zm9) (l zm10))))))) (b 50 (b 41 (b 37 (b 35 (b 34 (l zd11) (l zH)) (b 36 (l zm12) (l zd13))) (b 39 (b 38 (l zyy) (l zx)) (b 40 (l zY) (l zU)))) (b 45 (b 43 (b 42 (l zZ) (l zd14)) (b 44 (l zd15) (l zexc))) (b 47 (b 46 (l zP) (l zd16)) (b 48 (l zm17) (b 49 (l zd18) (l zm19)))))) (b 58 (b 54 (b 52 (b 51 (l zd20) (l zd21)) (b 53 (l zm22) (l zm23))) (b 56 (b 55 (l zm24) (l zphi)) (b 57 (l zm25) (l zd26)))) (b 62 (b 60 (b 59 (l zd27) (l zv)) (b 61 (l zd28) (l zd29))) (b 64 (b 63 (l zd30) (l zd31)) (b 65 (l zPay) (b 66 (l zd32) (l zd33)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row120 h21
 ·exact row111 h74
 ·exact row14 h68
 ·exact row127 h76
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row122 h82
 ·exact row108 h71
 ·exact row121 h75
 ·exact row21 h51
 ·exact row128 h88
 ·exact row12 h69
 ·exact row8 za ze zi zm ztheta
 ·exact row17 za ze zi zm
 ·exact row118 h41
 ·exact row154 h33
 ·exact row18 za ze zi zm
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row153 h33
 ·exact row117 h67
 ·exact row106 h30
 ·exact row16 za ze zi zm zo zyy
 ·exact row13 h53
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row107 h89
 ·exact row109 h72
 ·exact row124 zg zg1
 ·exact row3 h73
 ·exact row11 h52
 ·exact row131 h87
 ·exact row132 zphi
 ·exact row6 za ze zh zi zm
 ·exact row7 za ze zh zi zm
 ·exact row152 h39
 ·exact row1 zT zf zpi zzd
 ·exact row114 h25
 ·exact row5 zm ztheta
 ·exact row123 h81
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row129 h78
 ·exact row172 h85
 ·exact row112 h70
 ·exact row20 h25
 ·exact row10 zm ztheta
 ·exact row9 h21
 ·exact row23 h50
 ·exact row119 zh zi zm ztheta
 ·exact row125 h43
 ·exact row126 h83
 ·exact row24 h48
 ·exact row15 h49
 ·exact row116 h79
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row22 zR zT zg1 zzd
 ·exact row110 h30
 ·exact row115 h84
 ·exact row19 h30
 ·exact row130 h80
 ·change (-1)*zg1<0\/0<=zm10\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row4 h57
 ·exact row113 h30
 ·exact row159 h86
 ·exact row174 zx
 ·change 0<=(-1)*zm17+(2*zd18)\/False
  clear * -
  omega
 ·change 0<=zzd+((-16)*zd33)\/False
  clear * -
  omega
 ·change 0<=(-1)*zzd+(16*zd33)\/False
  clear*-h97
  omega
 ·exact row30 h23
 ·exact row205 zU zx
 ·exact row206 h90
 ·exact row194 zh
 ·exact row193 zh
 ·exact row52 h20
 ·exact row195 h106
 ·exact row43 za ze zh zi zm
 ·exact row85 h32
 ·exact row138 h58
 ·exact row36 zm ztheta
 ·exact row202 h105
 ·exact row169 zh zi zm ztheta
 ·exact row168 zg zg1
 ·exact row57 h40
 ·exact row32 za ze zi zm ztheta
 ·exact row26 za ze zi zm zo zyy
 ·exact row135 zh zi zm ztheta
 ·exact row42 za ze zh zi zm
 ·exact row31 za ze zi zm ztheta
 ·change 0<=(-1)*zm12+(2*zd13)\/False
  clear * -
  omega
 ·exact row58 za ze zi zm ztheta
 ·exact row88 h14
 ·exact row41 za ze zh zi zm
 ·exact row27 za ze zi zm
 ·exact row56 h20
 ·exact row66 za ze zi zm zo zyy
 ·exact row47 h8
 ·exact row64 za ze zi
 ·exact row67 za ze zi
 ·exact row63 za ze zi zm
 ·exact row65 za ze zi zm
 ·exact row29 zT zf zpi zzd
 ·exact row48 h24
 ·exact row141 za ze zi zm
 ·exact row140 za
 ·exact row37 h4
 ·exact row70 h0
 ·exact row197 h98
 ·exact row134 h36
 ·exact row156 zR zT
 ·exact row196 zR zT
 ·exact row103 h65
 ·exact row91 h2
 ·exact row87 h47
 ·exact row44 za ze zh zi zm
 ·exact row49 h23
 ·exact row28 zT zf zpi zzd
 ·exact row50 h38
 ·exact row46 zm ztheta
 ·exact row33 h13
 ·exact row39 zm ztheta
 ·exact row75 h46
 ·exact row59 h46
 ·exact row69 h37
 ·exact row38 zm
 ·exact row55 h22
 ·exact row53 zm ztheta
 ·exact row86 h45
 ·exact row45 h9
 ·exact row72 h47
 ·exact row203 h92
 ·exact row136 h16
 ·exact row98 h44
 ·exact row144 zh zi zm ztheta
 ·exact row94 h34
 ·exact row93 h6
 ·exact row54 h9
 ·exact row148 h17
 ·exact row145 h61
 ·exact row40 h11
 ·exact row178 zx
 ·exact row61 h19
 ·exact row146 h35
 ·exact row99 h44
 ·exact row137 zphi
 ·exact row139 h77
 ·exact row199 h102
 ·exact row82 zR zT zg1 zzd
 ·exact row60 zR zT zg1 zzd
 ·exact row90 za
 ·exact row92 h4
 ·exact row77 h7
 ·exact row78 h8
 ·exact row79 h15
 ·exact row81 h19
 ·exact row83 h26
 ·exact row74 h29
 ·exact row147 h42
 ·exact row71 h45
 ·exact row150 h63
 ·exact row51 h3
 ·exact row158 h27
 ·exact row68 h1
 ·change 0<=(-1)*zg1+(16*zd32)\/False
  clear*-h96
  omega
 ·change 0<=14*zi+((-3)*zz+(3*za+(3*zk+(3*zd+(2*zT+((-4)*zs+(3*zP+(zPay))))))))\/False
  clear*-h108
  omega
 ·exact row80 h18
 ·exact row84 h28
 ·exact row149 h59
 ·exact row182 zY
 ·exact row198 h93
 ·change 0<=63+((-1)*zR+(zT+(64*zd31)))\/False
  clear * -
  omega
 ·change 0<=zg1+((-16)*zd32)\/False
  clear * -
  omega
 ·exact row183 zg zyy
 ·exact row201 h91
 ·exact row207 h103
 ·exact row151 h77
 ·exact row204 h94
 ·change 0<=(-64)*zd31+(zPay)\/False
  clear*-h95
  omega
 ·exact row200 h107
 ·change 0<=(-1)+((-206)*zi+(25*zz+((-25)*za+((-8)*zo+((-52)*zk+((-35)*zd+((-32)*zT+(70*zs+(25*zb+((-2)*zyy+((-49)*zP+((-1)*zv+((-16)*zPay)))))))))))))\/False
  clear*-bad
  omega
 ·exact row95 h10
 ·exact row96 zm
 ·exact row97 h12
end AgO
namespace AgS
private def atI :ℕ:=(_x0 (_x0 (_x0 _hT 583 0x2a9550a9d532a550e9f5522a3544a855029f62ac5c7e3146381698fb1d636e2d8b3ea16e00c250bb7783b9f70c5112fb5f5bb67ccf99fd3fa7fcc5d950f71ea3f4130d41a82544b84c0f41182504a0d41dc338710941181a03401e0342001703206c0c8180300600c00c01c67ccc8080107e0cb18a314638ff8680d06b0359fa00c1a03c0780f00380700a2826040f81d036a0d4281702a2084109e2a6778a588a1142384708b11205804008010020040080100e01c0380700e01c08117e204039d1008030060b5116234b580903022c4401e004244f68050085d44800112403c0089f00203c4909300e250010022de1fc750eb) 374 0x40180500e0140181e03c0000000200403c00803) 45 0x80e0060046b)
private def atoms:At:=p77Pick p77GAt 11 8 0 230 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 8 0 230 atI
private def clauses:DB:=(b 124 (b 112 (b 106 (b 103 (b 102 (p77PickU 9 7 0 102 0x124f47b3f888e47318b01822b0b8b0167c2cac96679118e186c22a22c2250432290487620640a550713820814182818180e078b05a310b41a3732315765f3098c5c4d2f1956cb70d0057cba5fa693a262e0080c0f0904d3cb85cb1cf04f018758c00400e43647242d16abd640e9780404858c0) (l 0x4a12602)) (b 104 (l 0x3b87c02) (b 105 (l 0x4b92c02) (l 0x5615602)))) (b 109 (b 107 (l 0x4e13602) (b 108 (l 0x8c2100303) (l 0x8a2100303))) (b 110 (l 0x5114202) (b 111 (l 0x338cc02) (l 0x1a86802))))) (b 118 (b 115 (b 113 (l 0x1805e02) (b 114 (l 0x388e002) (l 0x358d402))) (b 116 (l 0x1284802) (b 117 (l 0x368d802) (l 0x2b8ac02)))) (b 121 (b 119 (l 0x4700e02) (b 120 (l 0x4691802) (l 0x4491002))) (b 122 (l 0x1f47f02) (b 123 (l 0x2d87602) (l 0x882100303)))))) (b 135 (b 129 (b 126 (b 125 (l 0x862100303) (l 0x1003e02)) (b 127 (l 0x2e87602) (b 128 (l 0x5414e02) (l 0x5896002)))) (b 132 (b 130 (l 0x4290802) (b 131 (l 0xa82802) (l 0x5715a02))) (b 133 (l 0x2087d02) (b 134 (l 0x5214602) (l 0x4912202))))) (b 141 (b 138 (b 136 (l 0x3f0fa02) (b 137 (l 0x348d002) (l 0x4811e02))) (b 139 (l 0x2007c02) (b 140 (l 0x1b06802) (l 0x1986402)))) (b 144 (b 142 (l 0x1505202) (b 143 (l 0x1404e02) (l 0x4c93002))) (b 145 (l 0x378dc02) (b 146 (l 0x1e07602) (l 0x5013e02)))))))
private def derDB :DB:=let p:=p77Cl32 9 511;(b 339 (b 243 (b 179 (p 147 32 0x20a2a688fd02041479c02d7e2d64a0c0a169d3f605241067806ac71470430654d835543bf9d94fc44c431e8cf93901897b9991fc47fa6420e368abf297a13dcd49414e47fe1a0355168443904a30e91ff6efe23a820ce57360c1f517f4194e085d8718289008cc48181a290cb819100d049f4cfe69aac271f8769314770b7b08cbc9f50bf62639670f7108fca8809cb6216c1eeb8759e02248fc10730d26046bd15f94d8b28297fc9607bdf505d2cb13e14f0513c33d8166943c5062136c883c9850e0419ee1d8051d4aff4ad03f2541f604456562e2b7064b82b40812e4658164b88b11908a890a8382740ce283e6b14e2c794e082e73407014a5f10e09a330a1c31fd0e1b831033a872c07cc868754e119a184279fe119b4b8467cb7848) (b 211 (p 179 32 0x20fe0a97f0c1ae10e315524c60df404254ee4580738f16042a147241a929c124fc2f5bc55050585a2428ae094ba33ba218250858ed8a4dfc384194b61d55fe3c51fc94fe0ea49516c57eaa6df290b131310f88fdc83e8013f9355d0162fdcb3122b82208bc1b7a904d8218350f70628e68308a1aed28c07e1c285f94e5985e309e052f8771695759470e10c23831150081282ec3d39c110281ee7409489060508bb204f8541e1927a9215be1a88874887e908afe47fc43351411af60a303047890374b8b123ce70c62ba0c151ff19c7f0553cb605c1357a39fa425ff87617ac87f0897e328c23594b00fe77ec13eb25f213f4c08f3d765a46bdcc30d7aadf8ad0427cb51f1af8efd2efd0f3e92629a3096681ca1c9db2e5c698e0837eb880928b00e70efc98f96431c11c827920f245feb50cdc9b83812a8c1ab1204b83366b868ba95fdbb402482fdbc314d60dff10a1b8218aa0dd5c9060bb43812dc31b18fa2ebd33f23a021d6b20bf4cf80820222ffa8219cc0808900840aae90ff06b1b00430483e69c955d0c10da6041c10c352a4274e47b08cbec3ac699617113fc67aa5a34c2a) (p 211 32 0x7b66189c9b1e1a059f8640cabf30e039fb5a1c22e0754872a68b886e16b7c3344af0c9714af0d0cd0c3245370c8324310dc06973a1c206cf0cd03378661529a86ec8ccff695c089333207d7719ea5eb41f23007c8f023cd96e082c024bfeb1470418476cd7c067e5db25461413c911d2484fe1870ff2cf235f5230410dc617f28ac090ffa432438863cb0456c50e719a0806c12c105b659190097aad98a8bda5e52022991029917f0410430e25d6041bcd9c14655d760497f9bc824c0080d96086c8608871414608230118e2869bac392d0428a5b0ff0c7264c000031d50418d4604c7e6df0bfeacbeb0c3c6ce004beee13f4d034847615fc67dfb4a1b1841fb056329fd250440415451418cb0d1de3a4305e5812c35e71490da6024da182797bf291163c467584c30cb254604612bde18bd2388dfe6177c79f61b42036a50bc651b8a))) (b 275 (p 243 32 0x8e5e36f886086368982e08b007661309c116015c9a5fc42071593f261f151729930e2c88306d5cbd2dc91c1ba9417716011f690f01c716055a1e1906e3d2ee19020b44e343fc564a0085261b8b020d8ff888cb1390311d91a52622383eff228dc494e00893e0902ead477312128220dd0241f70f6044739d223e08e01ecd862a68e191c3c5ec32394fbc346301f9870dc055b0e0cdcc324abfcc514f1cb3c860cba1b204ba719c1281ff86818217868) (b 307 (p 275 32 0xea9f37b1512bf80b3d457f27202b3f96be629849fd853b294f23950214030a00b9221163204b3ffe38b494a6fca6054c8245fee8a63a3fd992630f35efc69f594be1da629294351ff9e345c52204f8525c1c83377f9831322fd6925b021964aaa1cbf1450570f92cbe731516068273e218213382e62383aaca133f505f8eec1dcb614bdfdc809b4146807327a39f10c1a80818de001a1a4a24097064449ee097d70022b98b00aa020409760ff9f0c2990a5b8686b7be8578dd8874079440e52d0ff64d15850209e362ccf284c0a98219f7f05b35751812bfc562963e23966118703484a9f11ffa9a9ac40972244c83c24d501dc8429ce189f1bffd430c1a8de3d2d81b1efc11ca2a7219e43fe9860917c312dc53060efaaff10c104d5fb3d8d9060c65f628a88eea0c08110213141e9a993124819d9405ba0e2db68862f2bfc11d83870f9b5c4304318c6c070c5830275fccac1f8ca) (p 307 32 0x6f6af027715c179c480c463584edb948bf3193119445f52e223fa4b34bc69894a0d5e157fe830f948268f629f8c6549510208283fc92001927710496e30db498502684af075014b4bff0a5383512fa0cf00ee443ce7cd0cfa718204081cec810d06504500084489268382082a9e0907f95116f53a7803551413c90d562141a8d61361636b4680147599d6daf881f4c42968d30a8120818b0515001c52dbae34f028610b34fe4aec1c20d2dd668888079390e012ffdd06049c42a8499f1cb47418dadb0496414d8169a3e1b8d83f194118bcce8491fa2297d8e2c218a38219a3863a20b0d188611c4a5088feb197fef0b4273f96a14b46308da5387fc445e74ede42211f24f9bfcf4175c477e206df357b8e7d4ccc1fe6326aa202843d33da3294f9cf9460be08a76fd9003241041865177243a5261cac01c7db8623623ab060419ae08e1ae0820a78eec001005dffb0710d2604121120428b1fac40a060668aa84d0706a50404f4dc5805103fea291f511532f7953e64f4043bf0fac789a20003d6e5b82c3ff772f7a6daa887c49e0341af311fadeaac858c87f9cccff18fce6004a7684b1e87fe9292313ff7f56fd8cac0184d0433983299e5919f18c1065c097023ea842c244819205db741c32dfcfbf3b423a84611bcf73941504af7862f48cfff21fc2310fc6d185e5594632b4a)))) (b 435 (b 371 (p 339 32 0x1ec106aeb43048ae497020aa58245ff709c3e1047aac0e92434d83a65f2180aec8de8fb8df9860f761231a4585823ff4753941220ea990b6075b21c87f595f9ffd18f241a11f964f6c820ba432104391f88119c1239e0c050947731e063e7fe58860dacd9c21cffe8e61bfb113d44e608fbe65a0205f6172e240287fe003d52e545c54e4ca70d28040e0c4c580408506731f0263b9287a07b10c16f84386fc2b86122a07ee048c6e3c02a183a3ec4104040c452ec504ec78121a4ff3ad68344f9ca605c4e7e2a1ff19153f7e816f4650307faf14203394491330a9312162f529c146d2979ea2b91b79fcbe0ae153682d1481a61c020a59160d0c4290af25247c3a1ac93f39da118a450ffce3195c505ced6a3bb0ae) (b 403 (p 371 32 0x1c406432f34e1d8231ffb8cfc4d416b514c438040776efc11e100ad833a0cc704e20eab0e81067f19329d73e0d02107cc38b1614703bc14e8b268b82e2a8653883f446fe83477e66a9e44137a6084038a14ddd2a0529ce4b8df63dec048f63f268e0847068869b0e38102140c2873666fad495cd233dc5086a7089feb1c475f8000519538405ab39fdac28221943f0200a07f832a4b82273fce241425dfdce1d98a082540182043294899100846cfa5010624402da3c198e0817813739061373d25c15fe38e07685b33686f248106710755850401060040b8aece7348120024e576e9c08f1c685c17a7b82b3e7c265f8c310d88dfb9c3b3943912237e091a0e5c85a4bf0cc60459cc2055868a2c50b8a4d29ae2b478d781fc7314b90df21fecd3049c0fca8f81e69c8704d9119f9839701e52fdd25b31876fac7160857f1927e1f4c41584651fa4a0a97f00b96b90e34c3fa6196cdb4701038101131e0155b9b89b635fa10a3c196e1d60c3e45dfbcc514820134bf455c775560694b92247a01d6db8329c2315ffb0c48830fc61998a) (p 403 32 0x68830af55e590877f8eaeb982036b5ec33962dcbf038c50506ada412dc9e8062b080dc50db5d47f98c0b5fb1bcc5f1883e81f92a0bbe418305060d188067604335c3f22bae8084e286da8a6fcd6043d16940c1d8c2504880e82130d1ac9bf8c60e09a4863c2585c129928862b2c19e581c071b60d631e006b97505a9241fd4656e0a62cac4806120c82fceaf40187997541594e3c14590e010f84f3450c16de4bb04b6410d765e312028423b8c09b522dec325ce69068223b3a0cb56f84648824e85120067eea112886342069dcce48ae7e3ef04d6b648eeaa760a172cce1d60663fa52310ffad28059fdd4655941664fc93c3fc53778300e911f03752830e4832c9032))) (b 467 (p 435 32 0x3340c86a41b036e24136e0c02df440ef8240a0aa7835abd049047920c08f42aa08414ab30a1ba910823d8ce04fce916eddd39844bb1f4c280781d8280c2364286193a86b286338204d3fee79051a0bf796dbb29ec1511370580681a03536108dc81f9a9b05ff2509daefe1a861c49b5a0430cee43839e0641d38320d35d8505a1afbdc61f4096f210381d781e3de437fd0a3f29078c6ddba39db8c60a18dbc0947f707497f2d033e000a46540b0ca22201066b3b37100f961e01e6ec99f495208ee3a400da746faf963b208c1207f3d81800907e41124318f7c97f8f41a10e4bb0028903f2d1952634880c7d10e30525ff92e09c842ff7637e4a748eeb40d52207c241faaa) (b 499 (p 467 32 0x3029489f8e1088294209ef35cea484e0a84f248700c11aa1021491a087bc16d62436e27724477605c38d0e11a182e9e36a0505ef2b3c370cc899218a70150590c492e33b8461ca9b999f04016564bb357218520f605c3c77867711cd919d8291418146946d02ad9586d05bb9178287705c3b7dc2705087704cd0c580eda4207088a102905f1d16f42e43d9487048e608875e4cf83e70cb71668254fdb354770e987d90380a6706b28960d22acb0701c50499e512bf5599199fed2ba44cccc9f198a) (p 499 21 0xa2832a1832ce0619b065260650a0c3a01877030e1f427399bf7870d00ba6c0ca720c8a5470a40f9c852cb83206012323016d9543220127836721c8610cd250be29a8ebe3e24e45f8cde8c4a1ffb0a0a874050)))))
private def mkDB:DB:=b 147 (p77MapMask clauses) derDB
private def thDB:DB:=(b 275 (b 211 (b 179 (p77Rp32 9 147 32 0x1839d47869b71aa7a431f8fce18db25006427a04b850080040201008301201008040201 0x3e747e4e7892604489124c98408100950224383060c00f201c000122c6090677fe262222662a22244e8a00228222463c9cf124c08912249930604a8112242030810a0908245901210ef173c4930224489264c09502244840810183202420916404830610ef173c4930224489264c09502244840810a03121048b20241830877f898888998a88880020808a0888911e7fe2e6222266e2a2224008a0228222447f89888899819898a888820809a08891fe262222660662622a222082026822463c5cf124c0891224993084c1812a044811210390121058b20241893af1e425e0a16220a0a1636161616282e1022220a0a42261212043c0826286e08080a0a87bc70cf0431410433c10c31871c91450414441c110918b10133f3f1311113303771111110b301001123f131113303131101121021123c10002410400000000373fce319ce10842101ce3188a1194002b3f31133000311002012102313f31133003111212123df083012040) (p77Rp32 9 179 32 0x1170ae7f55af1788092225307c7bba2a0ca421fe77743f1f0fc7f07ba9128447225f00f 0x3fc4c4404cc4001c4c4004889f898880998188980008112dc4510845284e308c4010c65004412b9ff8e78e38e79e19e48648c08e48e786000002386667fe39e38e39e78679219230238248e08e18600000e08a665fe39e38e39e78678248648c08e09238e18600000e08a67e262226606e02602200aa200204222443fe3e027e2e2e141832320c361a32061a320a02420e2a1e06060c000002001e2e2e060c84b711442114a1384022802108422184412a5f8ce318ce709c0100c03084211086410c022bf3f131111337111110b00210103102397bf3c18f02bc1890204181060c00c18319870e144890204b8718006011a777e797063c0af0624081020c180661c3891a24081023038c32006011a7561b3f8ce1e2100834860f0c864020e0e8744a13528841e21078202e090180c1e090989412130986486979e19e08608208218640618718228209a00e0024022063826998f9f8988889899939b888082111100911f3f13111113303151110040114021023e7f3e263e4e062626264e4e12121212083e065606261e0e0e340c0c021802421e02262e322626858b777c65a2d17623c4781d22c8b51692524a8b460ba31825c06582b05647c9582b256cb4959f140ec04418831d2b7f8f8b988889989108a8888a088a089197f8fb988899b8a888a9088a8888891fe3e2e622226644e2a22222282822247ffc5cc4444cc89c5444445044504448b247e249cf124c08912249930244089122c2850000003182c00918184800a77e338c6339ce3180610886528c8318c002b711442114a5108610882018c43088412a5b88451080229425104610882318861108a94b7108a210045284a208c2108c621844579f273c48f2604489124c98f02540891210383060c00020440091630483007530f)) (b 243 (p77Rp32 9 211 32 0x804020104824020900824020100804020100885eccb6233a14f58db6954aa5d1b92003 0x814090240805417545127c9c7c9e7c4c9c0c4c4c10249c9c4c2424249c04042c1014645c044c4c750f8e7fe39e38e10279e28208278218208609238218a00000e4997f8e78e38e79e18618609219230278248e38600000e38e199fe39e38e39e78608208201e01219230219239038600000e38467df8b978b8b8b97978581818181978e858e8a02878e8b8b8f85810100810b8b83a177c74cf5c30c30e71c74071c75cf0c70c30cf1c31041041071cf2c31c32ccf273c493022448c5a4c98f08102134e002931230489080050a1428519322420c322421dfcff19c6318c6f39cc739cef094e318ee521084210873846720dc55bce349d610844918d3b0942210d61294e9204a1695772dc4510841094a258862084a521c4508441189055e7a65de28e58a28a21209659f99228822610e99e28a799e7e262226664e220060000202447f8ce318c6738de318ce3384230800108c657) (p77Rp32 6 243 32 0x28a34107b6dc5964c804c30a20a20c301041049041613041 0x1c1705ec22fe6262222002247000006f000006f0001bc0006f000d88f04c0480b120282f04cc40811eaa30935410))) (b 339 (b 307 (p77Rp32 9 275 32 0x406cd4ae892bcdc7a3b180c0602311c8e311704416aa492acceab3f1e4f239130281409 0x28f8918f1f9d8810800088880090000000115612dc45108e2294224084719c22108e218c42184454978a91c78891828888818891918181028e82888a8984810104810b0981088b0608a1fcd1c00470000400410c714700008514e04504000033cc6c40840040444400010040008f317011001011011000004001000023cdc04400804480440c01000000008ec4080004444084000000008ec4080004444080400000008ec4080004444084000000008be082480410280001be08049002028000037c10092004050000069e080010002349e08240008d00028055fa70e4c489122c6870e1c1270434e81273c207127739379228220818408e188012004200226019c0fcf1df1c70cb0c71cb1c70cf2400082080092003379228a28a004208484200004645f262c993162c59312102010a3820e14247010c14eb9c473884238c2140845284a0194002ae711ce210847184282942500ca00157388e71084238c21414a128065000ae79048001000637988198811c170582) (p77Rp32 9 307 32 0x87874a64d15cda6d654501e0a3694d0e1f351fd16140703211110706c07430a5340603 0x6a5faca7e080000400c00368ef8638619519a89288468880e38c50c30c206519338238020220000820801038200018c00400065c040111020c4018080c08ff19c631bca1180671908408c657f8ce31846f58c6708420104612bc3bc52c11451cb2cb0041000c304324924314128014528514c9f93e5e4b19c3c42012189432191a804301d0e8a426290f12c260b0583c16190c83d2f30b81ff1311053311101711d111111123e080112000181800000378e620102108c6328ca50082108821080ab697f46709e26230c66fa62c3b2aaa22244ff19c6319cef0a4e320ce11090808cae5b88a0108452ac2001440188a2118c111567467bb2fe0fe4bf78f4007b03810081f0f87c1e1f0f8400e170201c0e0b178dc541f150104a97e4bf78f4007b03810081f0f83c3e1f0801c2e040381c161f1787c3e37150a808254b9a7bf96bd7f7d7e2b8025782e0b86e1b816409324c8061782e058161b8021b83a208b22c806388581608621806a7ff1bdfcff13e00c9f82f05e17c2f84711e23c1781f03e0bc0b8070be0ec2084100e01c1002008a1dc3b8315bf)) (b 371 (p77Rp32 8 339 32 0xf9429270d0e16291b13132f2020151316161014141e0b0c0c2f151501019e10 0x4402de118422294213d5e39882f084e7784e7084aaabb8022025dc4005404f614405ae8227c6018c602b80000354a84a950992491da4881b552e4513552e4512a550952a1300c04c03012000b0001300c13f575c04c05405a05f110011101238000dc0006339c634a67343c6718e719dcc6319e818de318caccc4) (p77Rp32 8 371 31 0x7c5f49515c699e6f8fd7614c5d949459793c612439763528341c29269c101d 0x26f1421451430411c900308200008132fe328ae318c2109441084a55f12b11100502000222f888888911092810011199999889af98888a8008991ddddc1d7c000c4504880d400c8c94ef2450491010410131c7140243004000007337f18c61181e54dd673804110c654c97d34d30d34fb0830c310204125300360c9ce68238048220000208219218038030c00e108204288106180319dd4c042c000c0000044000c8efd4441c44440040048b7ea2a56222a224440400044c77a229212628a29218208410018400010064c77a229238428a29218208410210018400065bf515211151122120200224a779229228a2921041082042000195f28964a4a0400dfdc1c000c4504884440c4008d40d40004fd8018000000035a7f8e28a69a38449229608408e499f052022c40006f08010a006fc55d53300084d530044cf000040236cf001008d1c2bb2ea2d8eeba29218210410410018400109900055c04004))))
private def hot:DB:=p77PickHot 10 5 0 32 0x1c4ff388821d562578851f8721c0683946f19d152687365c7a661001b0794206d41d5f1ada026193
private def rpDB:DB:=(b 466 (b 434 (p77Rp32 9 402 32 0x364c91c352f8e0b8e911a55cc983486450520a8c032f01c990a8160d0a82c280803c1e10 0xc756b10202a588e9867619a454d90e3b8def5bff092922307d7f5d3ed59d6f57507250ac7c24b5343bd03ad55702030e12ed869239bd659c156b0a33bfe030e12ed92200192b6d96778c200360695d04d6541c94202c718b8c6ff112200187c36fd12c7b34ef48800628b80e1ba8afeecaaa96a57763ebb95b6a792a4438ad9f6ac8404061c20ce5edddca43b3d477daef14a7f9284bcc061c23b291000c97fb2a83e7f3ce8f39d931fda6b1c3430ec9542653514ee14061c22c03be3a4dca77b7276b3a81e96cd8454491000cd25bb3b59dd24f1b1d9b08029a88cde9de17de86f4b82686ad9f6ac8404061c215eb702b046691581c5eba0216d91c3703b0afe7674bcbf4c688bf35bf141846aa76b29e51934026ef58ececd5986d55801a6da14d3b3334e423553b5802e7599ec4a6633553b580260bb829fcd30a0391647084cb620b35fdb0c012b907b60ccc19041) (p77Rp32 9 434 32 0x3ca95b82e0d1ecb4620ac1838360c8c9644c59c1eaa3818aa89070a90ae40ce0d380db46 0x18645a764eb7e1a508d54ed601c79cec9d6ee3cfc3436cf4931cf85842a61c21481000cb73b356ee3cfc3461610a98709cd9e369a977f3251eee69f281000cdeeb2e13f760b739de164765addc79f868428764580aa1310fd954e1e030e1395408006333bfb9394ed9e92e45020018cf2fc171fc6a977947bb9a7cdbbc5d66f9c9783ea92e977cf7a436be6b53e357a040033d4f8560771cd4c840712373cff0b56df88644ec5bbd8b53c4947ee0ecd17ab8200a998e14648f7734f95b63d4f2512d9e902002716a4a9eaaa5a958c101361fb6e1a2749412c63fc094ae050354effdff6f8b5d5814a3bd7dd0ed7b5c56c26363436d4f2511272001ba49fc2a9b1edef16bab02e33849b01ba784efa545261da4dbceca2ef7b99f6ac84c6c7a9e4a224e81000dd2544ae146a91000c3db70b2840361b0396c83ed595ac21377dd6c940d5100a63731ba494bae5f97422001ba489c14dc5cf1c2442a69360349f400dc662f30ea561d916aa13b2771dbe2d756053bd7dd0ed60d390901bb640d51298d8f53c94449d2408006a2977b8404c2e2749a03149874aaaeb1eb49f6a2a0443b22c93d50988a1e4a76bdae2b681aa2ac840750ed7a21b90b0f04a8ea4a9e54db4aaa96a567dab21010187083311fa1e15eea5cdb3eda9e4a910359e77afba1dac1a72120281aa2015018708de36f9c06e9d0200ab26680c3843b3fc3577b907d57613b53dfa636363d4f2580c392206456b7b1d14474fe1a10a1d91602a84c429a8a8)) (b 498 (p77Rp32 10 466 32 0x36c8a2ac440f4680651a1f55e068b1064944189c19067080152e51a4908937e2916ce6068a7054bd 0x18a24e988fddabdf5c28f08d3b347927479dcf87d99165224081806ec9f68f08d3f7ca934594890206f6fd901283b5210069a42e4e7f0b8957be3543f11d311fb382711c3b542621d30c8f4ce537f28c806889dc201eed4e9867c7f5fd3f54be8a221503e59bb43a81610aa6ef71e4fa280d4e66d87e51900d2279ac061c278fe9dcc76be2c52b4b73d49e830804ddeed78adecf14ee2b77efc5a0427a030e13c7f2cddaa501a9d2f9accdb0fc4de69d1ee46ea1cad175927477cdf3e8c806bb5a2ad46428fce2c23750e568bac93b8f3f8b06d1900d76a89e6aa71cdd0a8753ca32080c21530e113778dd7ef15adda4e7388521b5f35e4ed5ba75cf52d4ae6771e7f17bf87e4ef6b1594f28c9a7bb501ecefee4fc387e45947bbdac7bbf28c806bb5f053d1ec98d6cdd4f28c8069eed4da4a3c9dabdddde51900d3dda9b3d848887f7a82b1aca80cf2c35dbf14084026ef76b0187086ebc288f72b78da36da5a77ac2b9fd2890821211da9eaca3cb8ecbaabf018708c76f61f9464035dac7e368db6969deb0ae7f3c6420849da9eaca2dfb2eb9eba361f946488cee100f1d30cb5dac54d3f9544797e97b375605eaf4890200190ccb0cffd31a5288f2fc3430ec9328527f635426272bd29481000cf37b377e273fdadcaef3475b7eb7a7bc6ed48e63751b6adb16fe2d897af49e0980c3aee1a3e6cf1b4d0221d9299080786a84c4e558b646e92bbca3ddcd3e7477e52944797e97e80c2ef1b12101f45261c21713f52efa4e8db567fe36d7b8e0c5b12c3b2532100f0a235427018708d5568c85b3bcd1d6d61d9299080aa1310f1b4e6375e1445c4f87b054a5c2caebbbbfa3c1f5496afe85020018a3ddcd3e5c79d6) (p77Rp32 9 498 22 0x406f0d9204c150b07c2c1e4006430da10569a01f45069a61a 0x640d8161d3a24070807eb015ffc01812fe4be1203874c8404057ff005fc8ffdc057fe1d4030bd0042a7dfff87fec4151901e0957a4b4dfeb3532129f7ff2810358601f3bfdc2d5fd42a5c2caebbbbca3ddcd3e5c79f91fcf0fc6240802d9fbc6e927be76b2153841299b87cbc46099ae61e771a90907cfe1712d7cd6d9e9234d21724e988fd9bbfef2a23dd020019cd3e5ef9e8fb6af7c6a87e23a623f67079dcf7feb2902067be73553b916019c5130c874785a44810359a3fd269fb254cb00f7ce94df5d8521a368bc223f95434fd94decd1c84109b0fca3201af8de773e166913a42)))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 147 102 255 5 118=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zv zPay zsec:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h27:(zb<=zi))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h31:((zl%2)=zf))(h32:(zs>=0))(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h60:(((zP+zd)%2)=0))(h62:input31 zP zd zg zg1)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h81:input43 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h85:input53 zP zR zd zg zg1 zl zo zphi)(h86:input47 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h90:(((zx+zU)%2)=0))(h91:(((zg-zyy)-((zg-zyy)%2))<=zv))(h92:((((zg-zyy)-zZ)-(zx%2))<=zv))(h93:((((((zg-zyy)-zZ)+zY)-zx)-(zY%2))<=zv))(h94:(((zR-zT)%8)=0))(h98:((zg1-(zg1%4))<=zsec))(h99:(((zg1-zzd)%2)=0))(h100:((((zg1-zzd)-((zg1-zzd)%4))+(2*zzd))<=zsec))(h101:(((((zphi-zT)-zzd)-(((zphi-zT)-zzd)%4))+(2*zzd))<=zsec))(h103:((((zphi-zT)-zzd)%2)=0))(h104:input63 zP zR za zb zd zi zk zl zo zs zv zyy zz)(h107:((((((((((((((17*zk)-(3*zl))-(19*zs))+(4*za))+(7*zd))+(1*zo))-(4*zz))+(60*zi))-(8*zb))+(8*zyy))+(1*zP))-(1*zR))+(4*zv))>=0))(h108:input64 zR za zb zd zi zk zl zo zs zv zyy zz)(h110:((((((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zo))+((-1)*zz))+(4*zi))+(2*zyy))+(1*zv))+(1*zsec))>=0))(h113:input66 zP zR za zb zd zi zk zl zo zs zv zyy zz)
 :0<=(((((((((0+(1*zk))+((-2)*zs))+(1*za))+(2*zd))+((-1)*zz))+(4*zi))+(2*zyy))+(1*zv))+(2*zsec)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zg-zyy)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=(zY/2)
 let zd30:ℤ:=((zR-zT)/8)
 let zd31:ℤ:=((zR-zT)/16)
 let zd32:ℤ:=(zg1/2)
 let zd33:ℤ:=(zzd/2)
 let zd34:ℤ:=(zg1/4)
 let zd35:ℤ:=((zg1-zzd)/2)
 let zd36:ℤ:=((zg1-zzd)/4)
 let zd37:ℤ:=(((zphi-zT)-zzd)/4)
 let zd38:ℤ:=((((-zs)-zT)-zzd)/4)
 let zd39:ℤ:=(((zphi-zT)-zzd)/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 8 0 230 atI).symm clauses derDB thDB hot rpDB 147 102 255 5 118 cK (b 37 (b 18 (b 9 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (b 8 (l zh) (l zo))))) (b 13 (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (l zk))) (b 15 (b 14 (l zd2) (l zl)) (b 16 (l zm3) (b 17 (l zf) (l zzd)))))) (b 27 (b 22 (b 20 (b 19 (l zd) (l zQ)) (b 21 (l zg1) (l zR))) (b 24 (b 23 (l zm4) (l zpi)) (b 25 (l zm5) (b 26 (l zm6) (l zT))))) (b 32 (b 29 (b 28 (l zs) (l zm7)) (b 30 (l zm8) (b 31 (l zb) (l zm9)))) (b 34 (b 33 (l zm10) (l zd11)) (b 35 (l zH) (b 36 (l zm12) (l zd13))))))) (b 55 (b 46 (b 41 (b 39 (b 38 (l zyy) (l zx)) (b 40 (l zY) (l zU))) (b 43 (b 42 (l zZ) (l zd14)) (b 44 (l zd15) (b 45 (l zexc) (l zP))))) (b 50 (b 48 (b 47 (l zd16) (l zm17)) (b 49 (l zd18) (l zm19))) (b 52 (b 51 (l zd20) (l zd21)) (b 53 (l zm22) (b 54 (l zm23) (l zm24)))))) (b 64 (b 59 (b 57 (b 56 (l zphi) (l zm25)) (b 58 (l zd26) (l zd27))) (b 61 (b 60 (l zv) (l zd28)) (b 62 (l zd29) (b 63 (l zd30) (l zd31))))) (b 69 (b 66 (b 65 (l zPay) (l zd32)) (b 67 (l zd33) (b 68 (l zd34) (l zsec)))) (b 71 (b 70 (l zd35) (l zd36)) (b 72 (l zd37) (b 73 (l zd38) (l zd39)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row129 h78
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row11 h52
 ·exact row111 h74
 ·exact row6 za ze zh zi zm
 ·exact row7 za ze zh zi zm
 ·exact row1 zT zf zpi zzd
 ·exact row114 h25
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row14 h68
 ·exact row15 h49
 ·exact row119 zh zi zm ztheta
 ·exact row12 h69
 ·exact row130 h80
 ·change (-1)*zg1<0\/0<=zm10\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row131 h87
 ·exact row5 zm ztheta
 ·exact row18 za ze zi zm
 ·exact row107 h89
 ·exact row126 h83
 ·exact row125 h43
 ·exact row9 h21
 ·exact row106 h30
 ·exact row19 h30
 ·exact row118 h41
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row17 za ze zi zm
 ·exact row16 za ze zi zm zo zyy
 ·exact row117 h67
 ·exact row8 za ze zi zm ztheta
 ·exact row21 h51
 ·exact row10 zm ztheta
 ·exact row23 h50
 ·exact row13 h53
 ·exact row22 zR zT zg1 zzd
 ·exact row20 h25
 ·exact row24 h48
 ·exact row116 h79
 ·exact row113 h30
 ·exact row110 h30
 ·exact row132 zphi
 ·exact row159 h86
 ·exact row3 h73
 ·exact row4 h57
 ·exact row108 h71
 ·exact row85 h32
 ·exact row208 zP zd
 ·exact row209 h60
 ·exact row150 h63
 ·exact row39 zm ztheta
 ·exact row193 zh
 ·exact row194 zh
 ·exact row29 zT zf zpi zzd
 ·exact row162 zg1 zzd
 ·exact row161 h100
 ·exact row49 h23
 ·exact row88 h14
 ·exact row48 h24
 ·exact row47 h8
 ·exact row135 zh zi zm ztheta
 ·change 0<=(-1)*zm12+(2*zd13)\/False
  clear * -
  omega
 ·exact row205 zU zx
 ·exact row206 h90
 ·exact row149 h59
 ·exact row53 zm ztheta
 ·exact row158 h27
 ·change 0<=(-2)*zzd+(zsec+((-4)*zd37))\/False
  clear*-h101
  omega
 ·exact row160 zT zphi zzd
 ·exact row31 za ze zi zm ztheta
 ·exact row26 za ze zi zm zo zyy
 ·exact row38 zm
 ·exact row69 h37
 ·exact row141 za ze zi zm
 ·exact row66 za ze zi zm zo zyy
 ·exact row64 za ze zi
 ·exact row65 za ze zi zm
 ·change 0<=60*zi+((-4)*zz+(4*za+(zo+(17*zk+((-3)*zl+(7*zd+((-1)*zR+((-19)*zs+((-8)*zb+(8*zyy+(zP+(4*zv))))))))))))\/False
  clear*-h107
  omega
 ·exact row136 h16
 ·exact row37 h4
 ·exact row32 za ze zi zm ztheta
 ·exact row54 h9
 ·exact row146 h35
 ·exact row40 h11
 ·exact row67 za ze zi
 ·exact row63 za ze zi zm
 ·exact row77 h7
 ·exact row78 h8
 ·exact row79 h15
 ·exact row81 h19
 ·exact row56 h20
 ·exact row58 za ze zi zm ztheta
 ·exact row57 h40
 ·exact row59 h46
 ·exact row60 zR zT zg1 zzd
 ·exact row45 h9
 ·exact row83 h26
 ·exact row87 h47
 ·exact row199 h108
 ·exact row188 h94
 ·exact row99 h44
 ·exact row86 h45
 ·exact row75 h46
 ·exact row82 zR zT zg1 zzd
 ·exact row94 h34
 ·exact row98 h44
 ·exact row72 h47
 ·exact row178 zx
 ·exact row203 h92
 ·exact row148 h17
 ·exact row68 h1
 ·exact row163 zg1 zzd
 ·exact row104 zR zT
 ·change 0<=zzd+((-1)*zg1+(2*zd35))\/False
  clear*-h99
  omega
 ·exact row137 zphi
 ·exact row139 h77
 ·exact row55 h22
 ·exact row147 h42
 ·exact row91 h2
 ·exact row92 h4
 ·exact row95 h10
 ·exact row96 zm
 ·exact row97 h12
 ·exact row151 h77
 ·exact row182 zY
 ·exact row198 h93
 ·exact row195 h113
 ·exact row138 h58
 ·exact row134 h36
 ·exact row51 h3
 ·exact row61 h19
 ·change 0<=4*zi+((-1)*zz+(za+(zo+(zk+((-2)*zs+(2*zyy+(zv+(zsec))))))))\/False
  clear*-h110
  omega
 ·exact row70 h0
 ·exact row103 h65
 ·exact row84 h28
 ·exact row80 h18
 ·exact row170 zl
 ·exact row34 h31
 ·exact row183 zg zyy
 ·exact row201 h91
 ·exact row164 h98
 ·change 0<=(-1)+((-4)*zi+(zz+((-1)*za+((-1)*zk+((-2)*zd+(2*zs+((-2)*zyy+((-1)*zv+((-2)*zsec)))))))))\/False
  clear*-bad
  omega
 ·exact row74 h29
 ·exact row165 zg1
 ·exact row90 za
 ·exact row93 h6
 ·exact row33 h13
 ·exact row71 h45
end AgS
namespace AgW
private def atI :ℕ:=0xb0d612c1580afd5f2bd578aed5d2b9570add5b0c82fc4dd5a8bc24aad159ab2562ac157aae55aab04a09312023c4708d11822c4508911021c432ab10a210418821022003faaa0fc1f43e0760ea1d0398720e21b4360690d019c330650c818c310600be1782e85c0b61682c8580ae1582a8540a013c6e8dc09c1202384608a1106b0430841001f83e07a0f01d83a0720e01b8340660c81883005e0b41602a0520a0138240460881082003e0780e81c0360540a0120220400780e01a0300580800c014020d200600800800
private def atoms:At:=p77Pick p77GAt 11 8 0 147 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 8 0 147 atI
private def clauses:DB:=(b 89 (b 82 (b 79 (b 77 (p77PickU 9 7 0 77 0xda68158b04620209e0f67d309b0804c0b860b4100c84c2c312f9e81a5e3c8982a3d05838504b2c87c8a0c0a0c8904424928060503988c863348044e3c1f91cca040303c14000102422121d8f88c582d970c0763b9f0fc) (b 78 (l 0x1284802) (l 0x1104202))) (b 80 (l 0x358d402) (b 81 (l 0x338cc02) (l 0x2e85e02)))) (b 85 (b 83 (l 0x1a06602) (b 84 (l 0x290a202) (l 0x721c00303))) (b 87 (b 86 (l 0x1b06702) (l 0x1805e02)) (b 88 (l 0x1505202) (l 0xf03a02))))) (b 95 (b 92 (b 90 (l 0x2709a02) (b 91 (l 0xd83402) (l 0x2188402))) (b 93 (l 0x741c00303) (b 94 (l 0x2809e02) (l 0x19c6902)))) (b 98 (b 96 (l 0x2b86e02) (b 97 (l 0x2a0a602) (l 0x398e402))) (b 100 (b 99 (l 0x388e002) (l 0x1705a02)) (b 101 (l 0x378dc02) (l 0x3a8e802))))))
private def derDB :DB:=let p:=p77Cl32 9 511;(b 166 (b 134 (p 102 32 0x4fe249a653f2bf9caa988537a94fce554740510482af175477211ee8103da33805327e450b4f2127ea54ace7a822161920e678e48af8190400299e28a3aac097fe10c802197c42195fd35416615e060b9c6737051b28115c7e40823d229ac95ff2c354d60c25cfacadc9d23bfa72529aa0d8e517fc6b1cc752bfeaf354048def14fc3c257f6529b16ffc6228235a8f91985707ff12b4a3bc52bb90fed48d2b285350e6b55dab15c08d50368298ec08415e1a22b04c04e1ba00f0a4380880a43730a7e19a188cc1ba93f86414b0c9d534c909cbc15c91451d160d55790824651d8a0d78667c03850e060e386601e9b862787bd868) (p 134 32 0x22b0a50472413c114b25fe49e5a0c180a211c68bfdc7d29413ca68600b4cabff6f965b0278a59fc2d0516d5c374b606744280240520fe382f82630a459f179108791c93107c5c433e292020009f4ecee834e43829da2df512f917cf5541ff6aa7a02113a221f7c7908c6559461414108ed413443830713530c15d041160c55c553f0770e96518255fd6b50ae637ec6b31597d6b1185351d43ff298abce15121ef69463ac4e5ff9ea1bb042258d24382c1060cb72642afe0c64823195ba186630a56f84e13a43509c87b04a90ac2d1f5650655380d1f38ca0951a1d2810b247707200526fe3a5c2e286196c0821bccbe63a320244fbea1ccca4ffbc9504526f2af07f40ae59261920bfc428c4840437c1c404706250fb9e5b947e3492a09609ec9e5847b74a34db908d7fd2dc4a197bb79ea0975953933b0ff20dc0a090e21ffbc7618afc5557fee3a0aa70a0408d063e1c3421429ae)) (b 198 (p 166 32 0x1724531ffc87f6a46d798a09b466546b3bfc67f25424fb9b623afb720861b34a2393c96c8c4b73911d9c0cd4234a8cf3844d850e4bc3ed11d52a61436ff0642a2a39fd42b310af8cd88e7c1fe6a66eba1c1267cb3584b95086ffebce54e29a393c8460a28eeb66b2456125d04514125f0220472e345818492453f800b0c72d974d6121b45089c21c18325c188bbfa25ca08b88a186198c0b5e250c67be5272d55608fb513c88f81f9461258def060f08b21c109d3e569e243fdc7d294179bb48bfee49a1ae294cf091464b10432809410414c30cb4981003241cd34d35c5d4f0c13454180686e118aff5794b11dfc6f18ce92b9063243446606510a5409846721fcb5043241c4f5415569835c37ce6047400013788fe778c8ff0a4a54e6e555431d09fa8bfdcd66e501e645feaa32611f5136900b06320500ce8823921987f04f60646c7045e26ab362fa22f262ff510df9db48) (b 230 (p 198 32 0x100404927b30cee00ba1418041845bcb1496801c926f14724344504355823384ea00613e0c2901851830940ba482eaa061b0697367c575a9013b43a09c137ff621f8de50c803294d55d030c00baf82e960b9e702b821d728ab8fff3c71cd6092116ba2b2ac7294ca868e96799476668300b26e6f48f15c14ab1420f10530738d53cd607290e10f79c47f3c7645f8ce544150490493fd208c873182530244816c88ac1e22194922bb06bb18f7599f8e7926) (p 230 12 0x200aba058174132ce826477a13aeb318a9e8ae37a4274d1c8501a0d12956ff194d02493d98572708132d71a14290e))))
private def mkDB:DB:=b 102 (p77MapMask clauses) derDB
private def thDB:DB:=(b 134 (p77Rp32 8 102 32 0x1e0d0c10cbaa220e0e2626200c0e0b3e0b0807010a010101014c130109010109 0x3154414480176178025d5cac3c743c3c08861c3c0c243c0804ac1c8485d41d0c84ad0e314b1470833c70470870c30c70d50470c104744b33400c0404c313f04d555451513551515544d5454544c82fc12016c959324b0c0008d00b1213040ec4c4040444444554489aa0881102) (b 166 (p77Rp32 8 134 32 0x978b3354497151557e5c39232c959533e662384558583538202010631c0d1b2c 0x1748421221080809308c2049ceb49023385ad2aad6b588210816512d6b296e22896212d65554010d474544c5dddc8fd549f45ccc44896d90db27800801a4353331033731101001081078630022b6c86d9208e08003008dadb0c86d924f043018086bbd675ace55aca73dc0029c03081662b75355521313293511153323bfdb3dbb5b908d5555695132d9a492401a3b399b3c58a8a8a848213c5899993938501a1d59556bc3870e28a873a281858a3ce850a04eecb0682692e8d26030080c060c24c9c060b0e80c18050b92492ad0b8ac5693248ac5696118d113c503205e48bc8949596d5a85558258dcddc94d4875c54448dd5dccc404c4064ec44c48dc5dccc494d4875d44cc48cb76a2188524365b21b24948c236fa7b5226fa7b5224001718c2101ccf7cdf331a6000ca9acd4868015449086e9249051486) (p77Rp32 8 166 22 0x8d221e2a1e311319161212109645608d812f7c6e37a1 0x2be9827987a239e8988cf852c841049a0419b8b8aae267e00789b40b2aa20267e00789083bae4b010680005fc0fc4d0091a00028000a000a11e18424080ce48e40e1430c80c604138e20cee6f64a56b24440044ca57842138def19400294e570c71c10d70c12c2bec0c214515554a140338638e086b860977d8184104136d9a09996c12292401b153133134081014200003123330022344dddd1d5dcc476208e1c80004880a8821010ac8935c10c32673899d51d539366505b1594c99d75cc)))
private def hot:DB:=l 0
private def rpDB:DB:=(b 220 (p77Rp32 7 188 32 0xbdd8b6d4a74a958c58b162c58b162c58e9d2d34b162c5931d2ad8b0e 0x25b2e273a4aab5f1f576b4cb8ab5d9d7b659bfd357d853bd83d43a6d402af0725ab6991a69ce69bada9ae6da6b6a5812bcccd07474c2ada6168e8466967a9d75e11949a156c485309e147a8059aa0148e60520a014ba7851b9214e738e0e739ba07292617c7666b3c4c551aebc26913c2a3640add8c2b8b90a7199bd8049d59561e7530a0d5abaf2f6c86af570a2c1) (p77Rp32 8 220 22 0x461e16d6b6957efe85164e1635ce1616f6151d151615 0x181abb5bbc9b9dfe046b6a7787dcb016154cf30b8e0f061b13c6f2d356e274eb33bafb776eaed2df6343576cceadec100d8b4d53fabb5c0b7d8e4bcaad0b1bdc8b7d657e82a6dae0eba16966d57268e45552ea4aeafb7a8a136a065775554b4f5781c8f8886a5c177e64f876650e9a7b1b0c6de6171e46962785f6ee06858aad5da5e7fe3b336d70313c3cf430b8f3eaafb76f2166c8172c373313c2fb727f2130ac81798861715f6e1b05de819b8def7971c1eb557dbb6b81514b85a1635b5323736d9e25b0aa1a42babedea284da81955ca1695b7f5a6a666858d6d4c8dcdbdd55d3d5e0545e7aeef85b77b743a7ba16c6d85376c2))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 102 77 86 0 54=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zv zw:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h28:(zg>=0))(h30:input9 ze zf zg zg1 zy)(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zg=zg1))(h59:(zy=zf))(h60:(zl<=((2*zs)-zo)))(h62:((zs>0)->(zl=((2*zs)-zo))))(h63:(zyy=zzd))(h64:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-zz)+(50*zi))-(2*zb))>=0))(h66:input24 zd zi zzd)(h69:input25 ze zg zy zyy)(h70:input26 ze zg zy zyy)(h74:input28 ze zf zg1 zzd)(h75:(((zR+zT)-((zR+zT)%2))<=zv))(h79:(((zg-zyy)%2)=0))(h80:((zx%2)=0))(h83:((((((0+(1*zk))+((-1)*zs))+(1*za))+((-2)*zz))+(4*zi))>=0))(h84:(((((((((11*zk)+(3*zs))+(6*za))+(1*zo))+(46*zi))-(13*zb))+(20*zH))+(10*zv))>=0))
 :0<=((((((0+(2*zk))+((-1)*zs))+(1*za))+((-1)*zz))+(7*zi))+(1*zv)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=(zo/2)
 let zd17:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm18:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm19:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm20:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zd21:ℤ:=((zR+zT)/2)
 let zd22:ℤ:=(zU/2)
 let zd23:ℤ:=(zx/2)
 let zd24:ℤ:=(zZ/2)
 let zd25:ℤ:=(zY/2)
 let zd26:ℤ:=((zg-zyy)/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 8 0 147 atI).symm clauses derDB thDB hot rpDB 102 77 86 0 54 cK (b 29 (b 14 (b 7 (b 3 (b 1 (l ze) (b 2 (l zi) (l zz))) (b 5 (b 4 (l za) (l zd0)) (b 6 (l zm) (l zd1)))) (b 10 (b 8 (l zh) (b 9 (l zo) (l zy))) (b 12 (b 11 (l ztheta) (l zg)) (b 13 (l zk) (l zd2))))) (b 21 (b 17 (b 15 (l zl) (b 16 (l zm3) (l zf))) (b 19 (b 18 (l zzd) (l zd)) (b 20 (l zQ) (l zg1)))) (b 25 (b 23 (b 22 (l zR) (l zm4)) (b 24 (l zpi) (l zm5))) (b 27 (b 26 (l zm6) (l zT)) (b 28 (l zs) (l zm7)))))) (b 43 (b 36 (b 32 (b 30 (l zm8) (b 31 (l zb) (l zm9))) (b 34 (b 33 (l zm10) (l zd11)) (b 35 (l zH) (l zm12)))) (b 39 (b 37 (l zd13) (b 38 (l zyy) (l zx))) (b 41 (b 40 (l zY) (l zU)) (b 42 (l zZ) (l zd14))))) (b 50 (b 46 (b 44 (l zd15) (b 45 (l zexc) (l zd16))) (b 48 (b 47 (l zd17) (l zm18)) (b 49 (l zm19) (l zm20)))) (b 54 (b 52 (b 51 (l zd21) (l zv)) (b 53 (l zd22) (l zw))) (b 56 (b 55 (l zd23) (l zd24)) (b 57 (l zd25) (l zd26))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row3 h74
 ·exact row16 za ze zi zm zo zyy
 ·exact row1 zT zf zpi zzd
 ·exact row14 h69
 ·exact row12 h70
 ·exact row21 h51
 ·exact row4 h57
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row15 h49
 ·exact row19 h30
 ·exact row8 za ze zi zm ztheta
 ·exact row9 h21
 ·exact row24 h48
 ·exact row10 zm ztheta
 ·exact row22 zR zT zg1 zzd
 ·exact row20 h25
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row106 h30
 ·exact row23 h50
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row2 h62
 ·exact row18 za ze zi zm
 ·exact row17 za ze zi zm
 ·exact row6 za ze zh zi zm
 ·exact row7 za ze zh zi zm
 ·exact row26 za ze zi zm zo zyy
 ·exact row141 za ze zi zm
 ·exact row28 zT zf zpi zzd
 ·exact row29 zT zf zpi zzd
 ·exact row43 za ze zh zi zm
 ·exact row41 za ze zh zi zm
 ·exact row32 za ze zi zm ztheta
 ·exact row174 zx
 ·change 0<=(-1)*zx+(2*zd23)\/False
  clear*-h80
  omega
 ·change 0<=46*zi+(6*za+(zo+(11*zk+(3*zs+((-13)*zb+(20*zH+(10*zv)))))))\/False
  clear*-h84
  omega
 ·exact row103 h66
 ·exact row66 za ze zi zm zo zyy
 ·exact row31 za ze zi zm ztheta
 ·exact row87 h47
 ·exact row61 h19
 ·exact row52 h20
 ·exact row62 h59
 ·exact row40 h11
 ·exact row56 h20
 ·exact row88 h14
 ·exact row81 h19
 ·exact row83 h26
 ·exact row73 h63
 ·change 0<=(-1)*zg+(zyy+(2*zd26))\/False
  clear*-h79
  omega
 ·exact row45 h9
 ·exact row100 h63
 ·exact row189 zg zyy
 ·exact row30 h23
 ·exact row80 h18
 ·exact row134 h36
 ·exact row47 h8
 ·exact row54 h9
 ·exact row48 h24
 ·exact row75 h46
 ·exact row76 h58
 ·exact row55 h22
 ·exact row57 h40
 ·exact row78 h8
 ·exact row79 h15
 ·exact row84 h28
 ·exact row71 h45
 ·exact row58 za ze zi zm ztheta
 ·exact row86 h45
 ·exact row59 h46
 ·exact row51 h3
 ·exact row90 za
 ·exact row92 h4
 ·exact row67 za ze zi
 ·exact row63 za ze zi zm
 ·exact row64 za ze zi
 ·exact row65 za ze zi zm
 ·exact row68 h1
 ·exact row49 h23
 ·exact row146 h35
 ·exact row50 h38
 ·exact row99 h44
 ·exact row27 za ze zi zm
 ·exact row140 za
 ·exact row37 h4
 ·exact row95 h10
 ·exact row77 h7
 ·exact row70 h0
 ·exact row91 h2
 ·exact row93 h6
 ·exact row96 zm
 ·exact row97 h12
 ·exact row94 h34
 ·exact row69 h37
 ·exact row98 h44
 ·exact row89 h58
 ·exact row101 h59
 ·exact row102 h60
 ·exact row210 h64
 ·exact row211 zR zT
 ·change 0<=(-2)*zd21+(zv)\/False
  clear*-h75
  omega
 ·change 0<=4*zi+((-2)*zz+(za+(zk+((-1)*zs))))\/False
  clear*-h83
  omega
 ·change 0<=(-1)+((-7)*zi+(zz+((-1)*za+((-2)*zk+(zs+((-1)*zv))))))\/False
  clear*-bad
  omega
end AgW
namespace Mixed76gL
private def atI :ℕ:=0x422db9b6b6c6d6da9b4b686ce729b33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a021da79c826e825a734d698d2da5349690d1da3345688d0da1341680cfd9f33d678ced9d339670cdcbf33666acd199b32662cc197b2e65acb195b2a41aa0905b2945cca0e5b2764cc95439d253ac90edb2318ec8990b2063e4998f1242ea4e13631d638c6ce19c2382701001bf6346f58cb1862ec598ab146266a4d41a62a8694d21a33f47e49092023e4788e91c27e46c999502344648c11722844c8911122043c8710d21842c8510921041c8310520840c81094126248809001fe2447f09011e238468fd1f83ec9f16a1f43e47c0f71ec3d47a0f31e43c49e87f1d64f0750e91d04ec738e61ca3907193a1c4384388703426803686c0d61a8348680ce198328640c6188308600be1782e85c0b6168700df1bc1642c0570ac1542a0532641482885009e3746e04e09a1309893009636c6d04808e1186c0d708a1106b0430841042012e07e3541e83c0760e81c8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e8d41a60700d81a0320600b81602a050098120220400780e01a0300580800c014020d200600800800
private def atoms:At:=p77Pick p77GAt 11 9 0 328 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 9 0 328 atI
private def clauses:DB:=(b 146 (b 131 (b 123 (b 119 (b 117 (p77PickU 10 7 0 117 0x1b41b00c2e8bc481b8191b26b85241900408305586a258ec2d1904110c6d92a0211a4a118488b2659981a1106318e3e11445820439120e8662a0540d15c301ac6c0d03281a0a0221285e17018158143e8160a8401f03c109a80d9aa0c8001e9bc320ce290040704c1d8cc64994679a407824098a20383e0e0061e002280c4298c6349a2028125799a671a0699ba6f8f43d8ee) (b 118 (l 0x5a96802) (l 0x378dc02))) (b 121 (b 120 (l 0x5695802) (l 0x942300303)) (b 122 (l 0x922300303) (l 0x3a8e802)))) (b 127 (b 125 (b 124 (l 0x1404e02) (l 0x1184402)) (b 126 (l 0x398e402) (l 0x358d402))) (b 129 (b 128 (l 0xb02b8ac2a89a2609d07) (l 0x9e2709a2601305)) (b 130 (l 0x5e97802) (l 0x3087e02))))) (b 138 (b 134 (b 132 (l 0x388e002) (b 133 (l 0x3c88602) (l 0x5214602))) (b 136 (b 135 (l 0x1fc8102) (l 0x2107f02)) (b 137 (l 0xb82c02) (l 0x3f8fc02)))) (b 142 (b 140 (b 139 (l 0x902300303) (l 0x1886002)) (b 141 (l 0x1685802) (l 0x8e2300303))) (b 144 (b 143 (l 0x21c8902) (l 0x5896002)) (b 145 (l 0x6298802) (l 0x2007e02)))))) (b 161 (b 153 (b 149 (b 147 (l 0x4f13a02) (b 148 (l 0x6098002) (l 0x5b96c02))) (b 151 (b 150 (l 0x5414e02) (l 0x5f97c02)) (b 152 (l 0x5515202) (l 0x5d97402)))) (b 157 (b 155 (b 154 (l 0x5013e02) (l 0x2208602)) (b 156 (l 0x2e0b602) (l 0x4791c02))) (b 159 (b 158 (l 0x2288602) (l 0x4b92c02)) (b 160 (l 0x4992402) (l 0x368d802))))) (b 168 (b 164 (b 162 (l 0x5c97002) (b 163 (l 0x2087e02) (l 0x4290802))) (b 166 (b 165 (l 0x5114202) (l 0x5314a02)) (b 167 (l 0x4d13202) (l 0x1d07202)))) (b 172 (b 170 (b 169 (l 0x2789a2601004) (l 0x1c06e02)) (b 171 (l 0x6198402) (l 0x2f87e02))) (b 174 (b 173 (l 0x5996402) (l 0x4c01002)) (b 175 (l 0x4e13602) (l 0x1204402)))))))
private def derDB :DB:=let p:=p77Cl32 10 1023;(b 1584 (b 880 (b 528 (b 336 (b 240 (b 208 (p 176 32 0x3f4ad381c9978c324aed8644b178d0e1cc2fb1a543900864804c264d704019027c161c81cd5f0d0084450dc0e70f8681141c86e3e350f01a7337d1e0105e6720e19c03ea1c2ac5c23560b8466bd708cce0e11859fa0a4cd4e11900c21359b8460ef0c29401ba1495bb088911844f3df0a0901844a6b708c1d381419cdc23336b846) (p 208 32 0xa53e788012896267e437e2a6087090477e7a6c089b82001306448f70451899163be090605370ea030ca4ab92f4e5af4a42501363c68549c30a50ff6e0b5109c6478d0a5b820e2846a2d4180bdc9adaa8c2970a838b4439a42cc983468c18b0730021440060ea22cb8902247b4e08d349a021283db281d9300b592cfe220392c1c330446046c072c5805c960f0d0328330dc326350dd7e3a9e02328a823c3e6ab2625e1207063c3a96ba130e062c0e901726d70e2c327c7edad70e2c2e3105d143906bc240e1c484c080293f81ee07b0018584bf1664f8341cd022958c02418174a2c1dc014886fe8d07240cc10b8ca9121749a3fc38d0a6b87257a20f13183b8e40d19049ff030800c39c4b832dc10e49ff1f0000f5658c0dbe7429ae0d5131838f217f85362488bf28d19ce0c563002200128681b1808a81990082be83bf890086e42870e4366330dd197bd868)) (b 272 (p 240 32 0x12fc178c76928c7f107e948487f8c6b456b00037d161604d42faf0d052e0115330138430905a5b126271e1650890143c31e01092d783b7f0411d7f1dd05b31a10583010718491466fe614381153394134b056614d004090d560c0908145c160c045414f80da167fc1890a1698342007c88204e70743c5e5713ff1fffa0624ff577c1050605c0e7e0496fe08d85060c5812a075818e8b82fa39b7fc0980c04381920409746738f0ccf0e04d602081222727e5c067b7006103005e81e064c031f083106c145f70c9705b02d41038123cc08329c1991c87fe0a421b21caa529c905263a20850ff7928d9f020cc704f3ec09f6913c095c3bf4a3167cf4f42c0f361c040c980c6b564480c4904098a4484c49057bfe8e1a3125c18ee09b5fe98f12348f156340832dc30d891907c9160119410bb20e01cf1e0172383c340ac20a00e58b024bf8f0305a0227743819eecc7150efc96244c580467f86692cc2109c85f877f31411228f9f1c833836a0748f9a05483020448151c107ff92e801a9d31da4b313fef1bca708be008a7f483ff68ca30bea) (b 304 (p 272 32 0x1020728311880b192fc198e08daf84a580a78cc39100955fc188653db810626a832dc14afc89f7b110d163d3f6004d5a14e060bb31c7067d64df264f18c155a70509413b1a017101330d7f16016ae69ab4224a898694996e0c68827f0e413c58db50e844cbd641ff065b82ba021e2e0f1800060a6b1226640264fc236fca7dacf32541ee14c810e9c672c114129ff18030cec46fd406b0ce61c08bc680f5dfc5c04bc9807a07287f9d062699702bca70438fc06cc6496ac780439bc6300030f0f983220cc7042447ffd706f19838093d120312412e8ed9f4a2b8708d844086036819b3a7fa2ace4594e0930ac9c31e33f087b24c1666609bbfc08d29482a70e4cc704da44f0437a39822066088266060e0202072623626c0201ee6af368a7c821c23e4372cd316304384cff0a04683ba04bd5561c38b41c13e3f381322429796c448108684c3167cda6e0869f25d00b9d217ed25b897f79d6d82162dfc2bf8d211b8a) (p 304 32 0xb36924bf58f045057690dcd6c344349a55e3741408018890b0c1816a6b825995fa6902faa21026ff98263320460aa295df816acc1a34fe19e29ec18005284df9d382d0f1f684672821b38140279fd610f058ff4fd2541449f227b10c1f52b0701810f0703192601028f03094d31031e0125ff8111980835521f8329c92bff0413c21a70c54c12d95442330671c74c15d83265448dda05f1a1ae9801013038341c132a5c83a85028b032dd817a6b82bf2ae2ca2a2c0214f8a8943fae2447262f9a82945fc161270518106243855e6409ce0a0978f878204408091009e3f1da05a60880ffe14fea335410ed4981980010006140813a1b63d41c5029f2820a001120654306caf4e70c2fd0a143800008a037b242b739c1462c4838efc670411413c7c465fc000f7db24321ff3d850fd041bc31c10433471fc3ac7a4516d07955810c893c89ec6306ec14250cd40c6805cc11d383ff0cfc4cb40768efc4a1f7e2a8217f8971e06a5ffbd9280810206b9902142a3961c1800820011ea0d3706e3202a1384250beeb1ef2129423fbd251a461b94ae08be11a6a30afe37d2a)))) (b 432 (b 368 (p 336 32 0x2a56a793a481080a829300ca690fdb090dbf28c2528256ff02152cf2998c890253821921db782b8a08601a96aebe0869342d0dd93a04000177c0fb520ca9ce0a441f8922783ff018a919421184b7c87bf0a7a7c8db5043232c57141bc10e510ff318b06340ef2e1c9480605c8331c9c47945b5dac174a508f81f4f60674cdc4a9f0073c54f1fbcb4041074e48383c3d50a87cfcc706a1353c040478f8fc8805541f36241c2c6804b83be2569d52b0000243728d0a7ba24501c06827f027b98525c323e4c290762ffc7fff5a748fa11a427f867b4147152213686d78e3fc8ce7face504097077db9d52b808210001f31e0d0727213fd21793bf74821989ff08293140b551418e4d23942131fe9e957f314525ff8311880941b61b8b29c10a6046683413f243f2c96056657ed3d20a1f8ea0865f22467317e2a71a4e7cb504c0fc001906b4223f3294105e217dd6388cbf239a16c4926bc234d4615fc6338de5388be2a207fb88fe22fc80198a8cfe272ea17f8833eca06a00a38a06c8ce08bff3863fa88bf1980338421094210fc33011221fd6168cb375416f51df04512ff34f0801c506105412b0590413413450cf0de6076405427086ef98de712ffd109a30dca50c7e119ee50847f38ca11caa) (b 400 (p 368 32 0xb832c11414c9bfdd782d05efcd150604d8b020409372256990664bc3f20d070645461f11014607032417c7167fb5324574200f66fbcf0d6606b6c50eb1e124d0c8c3106059d04325510ff59b36e0bfc467f117c5814cc464419f077c73fdb55170b45583d40d5191a640854205183122d274453a7fad60461050850610517c70c51cb51812181f7c44063a9ba44289522462c04200875e0478349c13a7f181df513fca0427f51797341094f3c1f9260e68800fc28306046830618826e082682998267f48b7fac94e018709cd22082821acc08384062fe1d2803e0540288a88683021f40dc08b787692c09f6c80ad8082b08f008006e8089023dcd140e80207ecc2a0e0a2657f33a483a8219222fe39209cc0811e10df62e0c47c0e04785130d2910293ae95f913ef62202287e72402e5585f758c77fa5291e4a5e873f19425f8d257540411238880871e45ff472c4ec20738244c81d20c3d122050d95e1c2853dc14b2011f02142fa1c03c0d0a6b86381bb022c0c8d218093bfdb98e0b9012d8289808190d3930092ffc188c404a0db0dc594e0857f0a4a0f99e3094bc6b881f9c6828615ed06d0fe2b02040122620f0117241e12625183003a681621c1ace0827c150230fe11200610d8a64b2486780337f2acc0841f05ce10deeb1c74048c460efe509fe35b89d08d39cd4652c4a) (p 400 32 0x857c29d957f154181051f8421f8c6b18ee13141d574c104001751815ff0431c3b5069c41d56cd3095fc820aacf16ff9d33da53797c40880fc2d9867d0c1b4b3da31eb4550c3060104bfc31c210df4a3011f7f519f0a400b4030449521c1107f7cb207f00a1c524505324904083b1613c559872b73118f033b1a015e0408183440811a480174f74085221c38916ab8659a5dfe010ed208204100a5f8219ec08b7e3cff01508d843e7ba75c2a4207827e6b20e2e990ffc4551a0348f06538673fe4441fffd8a2c612053021b9c606c8ce09ea17fda53d418254085c22b8b1171f87d2a2102480b2282682a208b03102082096ff82bc7099e361aa7b02e6661afe24027cd74f1a24038ab50aff8810a01a08f08a4c9d6e8b021ef340be207173a0e13dcb0e79c60c732bec0c2615389ba44094207386830e9e6e020a821c204c02e8228279257ff4c225fe18a08a7208302a8678251fec351aea081f866be731622fc8bfdc2014422f0484b8e7f5a0a387ce050087e78314d3028d00816fac31358300070305d98e09bfe72a76015782ff83979680b030068628aeae58688c3f9249218308a9a995e18a2b6c))) (b 464 (p 432 32 0x50fe0a6f897f821ba1a35907f860a67b0e49410796de608782e99a3e621bfaa080b92a262660021d05260419e2abf9ce0820525d13028cf91bffea9060499ce0ebaa7d000170409747bc1930654f7152bf227dec44064c80002ccd3e0c144c9804f69b88256421000b45719a3417454cff412c36536da1af38d6091f0cfe568f81d7c4228d222745cd9e256941b90150a42565a23d897f4bc42284a1d9461e07df0bfe328470a9b1005411c106f2c318ff6060cb8ca08960804586f0cb718336df3caeb1884c0243821f3c8a930274319029481fe342f9021608e207382b82cdfcae98419028ae6f413720930eac20b240fe7a74d4b065c26821861b29b02110387ee006c80c27861864207b0249fe11150c5f8a495442b2063026ae098c46070d9e18238a3b9bd0482d86eaec682082c923f9219e1b639e6b6745aa2c48e08010a582f872a209bcbe7b0e45bd50dc149dc220c36742805c0822cb84f1e1e590d211505f0d521b0095c954515375891e95901e4143f0cb0800c11c13c8bff7498d20b41cb8278582020c9bf1001b001a3c08936ab96923847a2102538ebfaeca11843f62401cfc612d421ea8a1a2000b90ff8bb8ec0c320ff98288c59800073932dc1201c182341d183021fd0b0e3158b37ed270607302e519c3d4ac625ffc811163284613ffa1ffca13fc652bea) (b 496 (p 464 32 0x55426159c81fc600fcc1082258e33153605bdc5069127f2ca4011c18c108004704f117f6c33c565832d4770dc9cf91e78232d1e7e11a2a6f8ccf85e477b0968c3ff976388d152f0493420ffc69297e7921e96807af8d251f1adc2306904105721ff0c14ad3895c43ffb3d830a7c1dc0640e10be04e9b0204e704250cc9bfbc6d2efe5294188504260705b5c115ffc804c34c03a1137f0e1145618b6e704904105f14d0c6ffc600c131d410c713ff2d760539562140b90304a81520c3ed065caa2e08f453909d02750025674aa3020c3c12a0d370edb1ce054ac6a20f81121c38339c14e2f990f150507a32201d6fc0f10c0028106848970a76d83520d277551cd839fdd631bfe1202e319661184bf2907f995850400460344bc360c781c65bfcc02847d09be07a874faf67aa68385dff886cb22eff0963a663022b1680e5691058d20ab3f1e9af160419d0645a8507240bd45d38c2e73350987031e013f1d2145fd187230d697065b9fb587a718238fe088052199ff8a29ec2c92383d6828184bf809300e990918e8f26009d809300c3aea580848bc8868a83828b9900877b6ba2eba0099f820f66306ba68a7262a0e031644023e1a7310008e2a1b22165403a94a3402a08a59ec961b7d8219278e5ce482689bfde18a2bcc) (p 496 32 0x6c292956240901cfcb5217f73d498a0df857e4418840061a0a4041bf068b82527168f3c01fc80e03f651824dfe1f228440000045e090bfaa582ba2c19e5fc11c0a085820b548480edc19ce0949e0aa3cf8121f6420270a026ed2601720c97052c4604144c040480343a041c0cd8049137b6878a60ac2d1b3819c0fe08ce518282069b63660202764402107822402816e6fe1b3a5403113636025a0a9b0a1a2e5402ea240a0a7616c6031f3a54075bc6f273fe6a0407e4825303517979e0e5c1e2040bb2dc306c0c4136ff9101b9d8529c1a387890705051a010185e91b7f0c70451465fd3405d819d11c50435993d8cbf1bca398e7f03c3bf81e1700e0ffc23514117be439c6509c28f8053fe80f0847549533bff821c209940e7cbc37e0cc704a497e7418421fa523107e509721da2a3915e04a0fe10c891a8c5898a15f9ce29c340d0ad9e63fe58808a5fdea9cc1957fee0960f75820aa5302040c1020548dd25c9705bce53c4bfe92c10511c3004251cdf2c33c55987d5bce5217f1c1856d8125d2c355061421a964f047afc07610413181891907c91201d901509d217b52b1ade25fde7594e1bac51f94611fc2328ca11c6a))))) (b 688 (b 592 (b 560 (p 528 32 0x176807a4d640044fe094c0f99480bf8083898f00947fc0f600558a3c29c994e0b9089de38d45008f00915643d14bfd08703dc3810e4cd70c10660ec351207058f209e8388900d02ca80a2850c44899b0081f480a39944018f00afea2c08404966ab1e0cb72c66ff764324515304130ff8d7358123bf1517c7c4d041ccf047bfe55cf60ce0a449495fe0a51f02088490a4529ee0d131810a14868392c48195009226f6d0f14c132472f8802155d1925260106231012e1edc321c16a5429a104428b8f2c2af1e0858c217f9749c16a54291106828b9e0c682120af812836c3716ab8a489bd9f3c7fe425e41827011f0420285979c081263cb9ce0c0020618907741df06443812f8d281369382377f231fce3684005bca2414b31c4e72ad4e0099f083ff08d6b85535085fc19415770000cf1f7f1c16cf604107b4435c54467fc10c13f714f28ff458104142a4438cb1790752451530417c8dfc16d6616c041137f0e3467441767153041f848fc5e43558b0e0c8161fc0bf5e4c189b2f429ae0872d7f841a0d2c3061fc9f0a6383802b78e040c50a2c3f91a5cd70c0ebc449c07247c046c9804444df31d3d34e4814f3cfcc404219fee5585f758ef10f4a2093e75b4e55adc217d774ac652c2a) (p 560 32 0x8f3d8b2a23413b020dc96e0870004f016bf4116020c085030bf20e08c37fb45ff86e639061b88020fc7ffa0a38423167e11a7f000ca539439fac3945413a800bf02041ed0a4c083a6143855e0d6a6e0961f342d336ac2003a2ed8906b4f705e285c4d203f4d412a28c1aff4413d81a843c5065cc79fc937d04b0eb0506243a90e044fd020000f463c0f85004ea2e099026c4cb9207b890a041b0186c0970a93826d1045bd8215460410812140e9268386e825dfe1042960d204023fe1ce29ec08e2417c1319d3b2541f600c132816100aa9ca70c0f1fff378c6507887fcabd3434f881d485eb394332bc06bfd0e7c23f73db2901103e01037f71667d494041de897453fb4630475247fade4dc2c78046bda0da1fc560449fa1bf20aa44fceb21410c00c9ba51241e082ff8b66bffa3493bf29411cfc0929fc052041d5eb265b9a187ee3da501f8f7f69d6529216fcbdf9424116a11a5efd86e34543b63b0a01387f0cb17ff0f10801fb9415c3398155ff8104a7303423b8605607bfb663282107c01a9d218d5631dfe7594e30845a2a00b0d7e518ea748c652c8a)) (b 624 (p 592 32 0x1406c32bf98b0600454fdd94c6053d9a697f118306fc3f600140837a2056f3a0439341c1903708c140dfd2bf227dec640e41b2adf6907f1941ba09fd09f22cfc64060b67a3535ff5a845e197e729505049137b6878a608d7908866bff4903f82d94c09e907f4cb6a0439d10023875e240a0e480000d2eb1a44090e0d30ee11098921cbcd400b702338207a93262382897c4b3903f0bd64283e8531080a28230fe25ff49e11c89265c086114e827920b6c0e678e19a0a2a9618a1f8128e58a3ca29265c08c306a9238618a2c2c386e1347e37fc214fc610f4c5070f6fb5904c10613bf36b05174375160441e55e4423f593127c19f32782c515097c8bf355710a5a761e863f193e217da57d429bf5e3295551447f12413c1043187f05934114191c0f231b05d61852d145f116541850304402ea14e7044159c4526fff041060c80bb0fff3d816c33c17c85fd612744c18b0c41fd97d160cdbfefc7813f341850294a704ab317e4e04a1b952107fe316ff35a2a3d2a9784abf8c67002f9da46df85252a8a2822d651fe2264229097d60a2a8a0a25a6c18833cd9953ec861dfcc837e37fda2808218618698a1834a218d5f88600492182b9eff61834922bac) (b 656 (p 624 32 0xf380483f0a9233f1d8108539a683356dfe5258369e7459f10c12ebf048981f411dff74f24b318126fce01af191177ef465f11db3d150af6831cff0493dd157f00604704fe4106544359810bb812d0e04382534129531c19ceafc5ec112637d74d5cc604a295fd2d30e04a8521c11e022f1a03ed3973052601166475610d9d1a03351ff49df1101645602070d9d1a01330429825124360ee02b31201a935e621bf887c83059805d80b2c549478058145bda0ceafc28cd207f2d911143e468680fc23bfce139d67aae2ca0184bfff4a33822c50444f00f6042810ba406e252a838e4bfe5897f8b4ce1042820923fb29e2a2c08e680126c2928d00897f79460f80a1b966109c352afe828225064893a248292503287f8284094f40254b706a810bfc174d37d7511cb31870412208c339ff04c7442feb2472cf6040408bc4b8c486c0660980e1fac041009bd0c780408403814051b94100a3494b804500d7e805e218d563143e0097e75b4632e8480442ff9463a9d237c6a) (p 656 32 0x102b2413021c39d25c10493a80d09012f1e015db35808123bfc23746bfc72cd606f2486fc00a81430c1127fecc606fb69b9f008f8227e7596a084d38d4bb8f462f98b308427ab441424a2cff2b6d4fb9870a03ad870a0139077f0e017053c61f1efc051f3bb0662950bfc5c4c25fd31610145dc09c4dc21d1d7004ad506701f406c445c03d415c25da20c08d780440ea07c0f700000041f600d052754704455f04bdc20f306fc9df2a113ff485b439f1109fc476d942422fd1a13fc6d7c44357c2399661890476923f5aea78e0423985f8220fe114b8238a4f71a62a4c09e8180117cd58d008248a2961140ee0d618a3887fcaca2c2985810b03e607a82531a298e1c147e020d07a4801233f8b2dc1824af60c27fb463f85252e4220fc4a257eb4aaab9403e71807a243854d40ca135c13c36494d4041b1128c58d8e8419541c17b113f8003c056217c211fca1b8d053e2c05363bfc692943bf86791968187c4277ca3594f1dbf143167f0410430420af4c1ef12d30dd0435981147e3468230dca31ac350d4de0bfe21fcaaa8e10b3a217f8214046cd0208209965d3a0e28f97540850614389a20c78d0a73820c42504efdc31dc11a31dec0014299036c084179088902141a6e188bc9bec09f68b3e0073902f885cb07f82fcd6a18248e698600b8a5a2b961d219228b98e59b40418800e4de4c608628a4cac)))) (b 784 (b 720 (p 688 32 0x58331b4d80090a146008a04a9e1a13ca4ea8a8a0f1b50a04683ae473b70e0cf74d5125fed006a455810e064817a6ba29b1411d06d973fa00919f96631e489bdb43c530479608df397e37a422f0cbf694e504796847cbdd160419fbfca70458691c5e8c7436442c98047c940c2068fea40edc981503fc124bb570c760caaf18c0caf446804b1a068cf20b4023983fca70429b280611e313f95c2b478b31c116332969f5473ff1dcde613593d831c329a0fdf0e31d81263939a424f18208046a9535649ee0996100e9888a8d008d5e677f017c489a24c6952dc12250dffe0b28b12fc08f6e5b8298e8c101b7f831840931f96c0ab6165f8430064db9bdc6382c9ec09405373b90510085068c4810e3fff3dc33cfe1cc066f943d2141545c3bc32064cc1050cec580718321ff810666c83022c1ad31cb05a11bf5c28456fe84415c7243f432490d13c70d76254d70ef0c8164706f1e114ff501003150b090c87fd160c93438fb157f0a68451810890c87fd0607393970423bf60cc4217c4df8c2df9ea0c000698e482608a961a22b7e0983962d61246f2686e865bac) (b 752 (p 720 32 0x489bdb43c530648b0e627f6418114b4dc48131c10c8d0c4fe6287f04705904b605425dfc20227dc0a521c1ae30dd0710cb2e800a03d21820ff1472d46044ffc481f9661083ff19c30203e909ea083ae86800760440a237f81021499ce1dc33f948df9661b0969227e759ca08960048a0282408b2a47bbcf4ecf70ec51f32ffe489f7b210126a7efe465fc25091530411c87ffb4181471d1af6609f05362c102124798541c19c349e8fc4605f1e8a4cddf521c3812e046820c16195060c0870e2d8706eb0ecaef84df3002108ee110484f9ce35151ac61172aff4d33ed1081e104d1670550d4607370bca7f95a4b057fa84a1ffda18a2a595bfb422800398408c087afa086830a04da5f0024a10406a3f0663839344d7e023bf03dc08e087ff86730242735c02041206010c4c0259c7f9a08802a6bb7821850070a0c097cde493bfaa28618224ff38e59cc0c008827e08f884ff66e317e3dab1049e8a6aaa17fa99833eae7671a01ffc420f92e3283e0661a138c2d5913f88d451c46012877d2a53187f1c60873c30cb45d0420454fef4da604fc8a4ffeb8108912ff045dcc604b1a93d4700be244c11e4c3852a7b862a359c0b487f885cfc0244844ff86ff45432347f3552d1b1a012ce50d0e7349147afc20410f90552cd379b410c92da604eb0d7e805e214f56313fe5084793ad658c889786bf285bf7bea) (p 752 32 0x80a681e299bf8092930086b8250829fe2869eb9947113f867b0e2aa3d7f00f1faa4a02489bdb43c53057b208cde87022000cc5cca8339c1244deda1e298324ba82b823890274080f45459cf6f36a0306d8e1ea08e2aa9ac018e899f832a2086c3062222fb9d8b27e42020c0af1c480810714302d23f59d0683837cd3fe0c88b3a02a01069409b35e1b867f68f6287c132cc210bcb620bed5a6aa80020092fe264dd072e40c2108087025c3812e0d57044ffe46c1d5704374544adfd23018f3cc135461c104e16a3431c7f0491459a80e51fff752605a2a6a343b502f940924724bf067b8620f626f09fda56fe4182dc0b302041f7063c09e177809f026d17041bd11d14f447c62078e230a41ca453835a4800f42043a321a0f8341c1030f19796150820d0b260706a5ff0f5569b19c515101a322f0008b004881d70c29ee0d28ee270e41568c19d200b2817ab3d15166b82397035a181691e026017a638202027e1a07ae530202365402c476704f5491de04b832dc115ffe4e98b2e809698b0c238716ff7430c15c10576040819a0d902c001f87321c9ffe6b8210cfe3995618c9c37dc3ff89875d45608451fa72768ca30c0a))) (b 816 (p 784 32 0x96ce397abeee22064402c48702b843b578e4081029a85240e806a599f95009aa9d181c98f27009b8195008d3e8ef9b927f632029e0029ba028a0f121e0a540685ff02ca44315c18f241006d6ef9abfc18f0a5b831da14045509e3fc2a6cc8c098e797227f8507b4785260408d61201814e4c0a4e091ffdb9902ac081820c2ef4a041973dcb0100d111b709258b0f2605030232ef778d01390126010000328701dd23a72201000125093a18410b6101871a8a013a01201563a005cdbfe243854d2208139c13e45ac736044240afc296213f8b0e040a2e18e8f84188c404b87b675298e0a03cfc4baa2d6327d2224fe44fc672830e9f1000058f3ac40b101203b50a839a040878a0e8bd2604e1fe64b714140cac2d085ded9ac098043bb66893fc50908fc860418827bfbf0420285961f1a32e6b92489bdb43c5305097507c420429094ba10b9f223f329410a4403a40251077925260125ff830f950d95e1c28529c1e13dfe09ffa8ce18099f0df2909ea084bf6dc2f0beeb1bcf1101252dca579d611fc6b147e9ca46748c322ba13843f49d25283ffaac6fb87ff78de55943803445f8c611fd692c2a) (b 848 (p 816 32 0x3cbfd410475fc755f14a6042820c29980745f18172c5190a054f83029b860ea211e102b13022dfe82fe0aac8a0820a6c08205201b7b62c19b0a1549a7fc98102051785041810091e8808947dfc4454c87559f8e44c8fe0378b2e1cb8331c110f980b26ff84011d2823dcc29ae0a7079c5d2053c489de5c098e0bf6e07b00309839934457f02639a2fc8001e660b3e264416117ee13a66ca24255fc3af8302f7c21a9c2f5aca0804ddc1ce00051a135d878106738a3ce5e7e0181470b4227efca09ac1b32781c30113804611008f4cbf80deacd8ce0e2f02e3e11c7f5d085f2ed7909ca38627971fd8f7f85311bfa7398c2d883e921ff896bea67626157823e217883ff236722c20223f8fde6e226abf9080808890c81ca0e5af6b2c08102e40a0e2a002c1b281c98f3310819500830c41ff12611871b3c1cb8e7a60102dc1a4e884040b31b207f8d0744de5329cd705353c89ec43041c00f2c2135a2f58d068aff31cb8903f2cc2132fe3a8294d839bcc0bb6be4181027409b3dc1244dec23e08f207d04f921ef227b38c3094f031719a521673f26010385010c251e0d09057f01017167210342010c4aff53840814e12cabfc5d00a44dfc106544355810d7ee4841f04c674c6eb1aded0897f3aec07ada21fd6107fe1194652c6a) (p 848 32 0x665cd1a2394089487f92f081918103938f56a9cf930cae40020082b598b9829300b37bb06f9837f20380fd9461959be7e22027820e864fe083d9213069a2dfe6ae830208eb19b909819cc80fa24e87ba044943f8a1f208cc0b0a61822860a468c1ff69b03575e7deeae9208e088bf860fa7b021c069a34334d923c020a04e4b4066fe63c022c059a460489863c0b48a2aacb419a782297e13e0000089f8242ffda8c09a0a0a6f30b04283062c0b7021c0bf120509b55c1b868f47c450408752208efe0c4600204a0db0dc59ee089c075b4f892085950a1c86c50108f99300900f00640282b500cc1301a44380c6bc8b00ab2850ff63d41040a0c7f3020cd74c3c272662cb04225870580a8d2e7b86c66fd20e04ec220e164c021d594a77c188f2347498204d71e6377e0c381020c386102e2910a34f882cdc0831a543810a55c70530b6410ad5160e7263c088dfe0ca9ee08e150c6e1062321fb70cb704151018cae8a014641e7ca80497fe0c46202506d86e2ca70620606737f04a0f87c6eca705a8a2a3f8311906890e464bf066b8255531002e2968ae586ba219181e39669e49400a3f970964821c0c)))))) (b 1232 (b 1040 (b 944 (b 912 (p 880 32 0x51cb86480e1e1984e3c323e4c9c6e4d44431c96b4387067397167917207181161002992fc19ce0810295383630820d076c17602f4f706e30fc1ff84041287601c7f29d67a865e0af3400285f24262b0e1c19ce085b1c5ce893ffa210848fff8329cc09049fb4220fc2af80a5c026518d61d92ffca8a88b3fba3b705e02649040f1a91021927da0aa1aec88b567e40d0254583167412f011006d02b498555cf0cd7fdb06318ff089087a45602245dfc17c16d46169a955495c110fff4509a841141648dfd94d810e54ab923b408d46844d5566ce705e8402097ac037c1890a145821209bf9031d471cc0923dc2041a0d226027ccf91a041a2e0837c77e488eb2477e29f223f3cc34afc89f7b1101204442849f774220fd63103e09946358467207e108ff5085c50fa04d6c8385247afc0057094a450634050fe71c50c165814a097c4a81bf82b077c61f39550dfcc33f710243cc55a40e9477138720c25531663066cf83041048f6aec18102938a518c0210f3893c42f7e284ba01b6fcba87ff86b30655438c9873825937f8ca067b676408abd21b6bb02add991317e108c5f0850d16fed0a569283a8b1f8bdf8a108082d8e58b48461ab821927c64860925b6c18ee23fc87f84003883cfec260a04a386bfe9cb31b0a19a9ad0dac9fc7506e3137e49fd028bceb33fe5a82dd24ae8827ae58627fe2c2396682f8408c49e782192a8b6961c0c) (p 912 32 0x9232d7f1149b4d0427f12018c4c307108100521f47dc42061f3907c4206756ff0d010417c3ff10c100648c4e819fc5806356ff0d125793b86432bfdb0e06577be1c02e46a7868135f0c83a5b50dc1b381403225002439406af0cc2a7b90dc6b2c7f0d4447db294762c0e09276c762403305c7814f62c077a9c6e1c021892218393d0b77c3560a61c87063930c90303c3314ba810b00e78d0)) (b 976 (p 944 32 0xa863cf872d05708c30460a0a81608c220503c2106405c23058030881340bf801c82582f6843906b6f0cc2bbe1900d8ad3f1140ec0f86824bf2f1743d804c11080471483fcf6153937fc1cb00001b903d5189025ce70c116ec0d18ae080da300034ec56930a1c40035e11a0e187b87084480c94900601cb105300beee8007fd41854204c9ae0ee2e1e1a28b59fe1a887f8aff4a427685611cfe1baee3414c6c6192965c3252f386435169f86a4d6ce198280c574009c468047a6c706815ac6804459386607587c3451b3864) (b 1008 (p 976 32 0x134420f22383dc20a4105d3831075184f88711d0297c330cc29380e4a7a67f0d438055143904d3f61a0e94b0862074ffc340b815490e5982e1183632d7f0d54e9bf868ba48350e122ae3f0d4e4c07868a59d84e1c801a500dfa1c83d11a71194044440dd5601adc391df4a1492c138440d03611034078443b00e110a009774a148208428d9f882) (p 1008 32 0x5ffa07f6e2222805cdfc48560502bf890f10be8111c8025a1a3083d7c21e98b68796045a81e50a9d25c5672f08c10460488fcca990c8605854e786186a34fca50722316e33c82af96e5a9dad1d548b796156a314028814234383169b828197d707fe3613fd98e3ea6763a5ffa4808312142d5025068f9104098e0d955e4116d8767017204b7052428e1ca00121480fe725913e04e73c0c01cdc381662c1979f60306043fa8349c1141343541038a0a347be31c54410d360cecfe0400a8c182d3461cb8531c1207f04de422d618212ffdc53181842e2cf10811867cf330d811a0156be5b3d825fe3b292a0c12eff8716fc4b40014a91027cd714fc81180bcd2c525830b386b80a06d8ee0c546043a15e3102717c4c307e128f652541a948527a010105172201a809057f120a8d50a022420735a1c42010e7fc88e)))) (b 1136 (b 1072 (p 1040 32 0x27c087080900888cfba02282086770294570408d47fc1fc52726b65988e888d1f710845c10251224b415c230681f08810040108804a3a11245bd2852080200d08a9ecff88807f8029052f01687f1193b2d56e2392f3d05fc48004085bd890a19693911ce8028f8624005fc21f8487189e8188e7512fca3f0b7c63f2650bfd5294e4046ffd754712c09e0e4285318111885a416901091b192603b3317f2a186df211641814fa24135b2080c485d02259d890) (b 1104 (p 1072 32 0x91c772ac219fc7711beba4c613fce20143ff845ea8ca30baa2987fc081a918281260930b1614d70ca3a87bd0c7e230c3f5dcc506781022ef8200160820c7c29739c11c0ec20a057f1a01172c5c435c53e7f5cc0f0690f9a0a0cdab1e05070c6e0aa28720a512ebe221a36540d6282fe3402cadbc3304dac15e7afd19c718278d31c3160588ae39f10831683e8a1c834ecb4f8881d93ae1e22020d022613922c09845f197190a08bd823c5364b2cde2213322b5f88868190fa90e413c6710008df31a050f102b0c660c6105f856bf110304c5bfc440611de1c7c43042e0860172458046367c84f846d890a0de830a0a1f8ca0f865f84b738ca) (p 1104 32 0x5e086c072c5806584c32060fbd20bc430e655c7e1a82050010fc24126e8b110fc248e30e18668a2d20a218688b1fb068340223fbda8b0c1c3e3a1ef8860ccab8fc35071cec2108ec581bdd8486be8b0dbced58fe22ab0907f821c8207e108522d0430b49eaa293124bfe02b48c34bb004aa4b66b0e042fd32140f800a41811c40d7065d7d3821ff23640a50fb85c4c08302491982c9804200da100665c680558b1f10c98aa58fc441c866bf10c1a911a80706050309477b2a014417873710c1a154b1fc4504522064172c5821b1524ab161748125cf9e70ebf4574b0e11026e1edebf457067900ee8900bb9908d106048186a0bf950082bf0b04e48b0))) (b 1168 (p 1136 32 0x5c33bfa20b3001c40bd2a32dc1b85d7f200c4305e6300b426cc705163c89ec43052d7c140e24586ce9430370ae1a087ffea39ac0ac0f7060f14c307a7fc60c410488802ac109fc681675d6bf110115568f86a085488780e78b054005cd060c670c77f84ae80aa0c304200821db4b8725c5e1cbfbdc65b049f28c3f29413e3501eb413b1a0130e1f9de631155f2141cb181c97e29821a054cea762c2604227f8f0024285a6a10397e6b8e0882fef638103a4640127c29735c30df7c81ea14e8c94f4a706165d111c4306a020013cec5849c024d508921a68ac2838900f800a5c68a8b01c0d067222bbfaac101b5c585e225185ee8b019410b2d590541873b261fac7d0a04083022d59f02341850ee44990e0cbace) (b 1200 (p 1168 32 0xe497e299be2a0fed8da1f88a084c20bd88e08738614830e0e11824242195c8ef634021918220b9a2c261ef108144323ff9c1258d8b74b44c62e2216be241e843c0019fc4111c6ff8d2505442bf10c199201510a2b8730f78840d14226b808a8ce0ba5b0204446423c5104b8047f1101825e15f10813ac80c1082828ee082cd1f3ee80ca088bde1078afe62e94a520209e59a7608099c649081ac8b01777b12015c0161108016010c9bb8ba09a30425ffe98c37ac1df132c6851a24896e417f91021982f6b35f92e57312d010708801e06a9c330a0488301b384c02419c1f2961955f8a6939f96c08281958f970cf306ce130083253fcd220c4730b805813e6cd7173f8608cc0a20fe50061e3127f70ae1a4c) (p 1200 32 0xbf7f88686e92e33b9b4fd7912fc3ff1d01acbd7f163749919d8f26859182487e6060ec24ab65a2644029e07122624021a109f388a08aa8f3e4afb8c8a801095b9b110d0322010c0f181f70c670ac3e48c8892084473181783506348c0f5154c000034f92e0d480fd831e8cac4ad8a03034085204488d80a409141c10a171c279cc6744898500e1f52131f98cab8b998996e46704a2f8865e8569a94a09a2441521161821a2198c08ae00486f8cc5470e42f08fb18c3808c81a9c1241bd0424143f1945d1d9047138ce4139dd4b3b160323f4f4b1a2c02de660217022c08f303dfd8ae083c08984a5013d8f0090928481d4a23f0f0))))) (b 1392 (b 1296 (b 1264 (p 1232 32 0x10e2904e403f8d1c02407661cd70440ea388c141c0e1e140c0cb8042a49d543d912445902a81dbd39eb1285ffd9aa68d3f1d4a5a6429e0587208035fe21623e2de28609081ad084697e16a72033030433f867e543ff89080810a2c1d16635282805cb7456d268a20abe5684b331410a0f88107dd28ee0859e1419464447724b1f9462b7e470f442d7e713141a09300ac52418c944b604584d12407b04744a606e113866081d2177243e338290da1063ce2916008d028bb88e2a8041a40e0233820bf0d25cc1811dc11bf071011c1a492e337a0df63982c98e7f08c550643661e1c145806431c141df2706838ffe147d0db8e7e26520b0e5c5ae2103081c5ae2103c404186e023440f244025a7e08da56c3468d3fa6196c) (p 1264 32 0x3a052c988e090ff337e1cfc2f2a469894a0cd0ae81096a3468325c10484040619c534164b625642af10c16fd2c32c3f366145b7b2d83b491b3b11c18030821ebec76046c30554470468141cc28ae0aa056c188e0810714a88e0ef0dbfd86321aa800062c6330248b305300682282220630e908c89fcc5506782ec0d18ae0cd0b041420600810e08a36721b83be8c6089de4217a5098e8221f0cb0417f1a038fe9ebe130e023c030f21b42283f823b032bc69798e3e320008203fc1230658216803853222a231a5d270449f417439d18976696e40ca8ce0be11010243c10184859301a3ffc9661b81a830243824c28104281839e92f3d2dc0081f8251a603396e9619750510198eb1a72bda60965921bcc085a945702efed84507592896b16808bf92a92eacc)) (b 1328 (p 1296 32 0x217e188041e28f8adea9880a45a19ebf1927f3ac9504dcf99208143948fff0862b394b88866f9c670a427300adfcce52cc8e59fbc4304440affb495e3a89bf1ea8198ac9484271cfeba82632e75c0012b00061b72dc163522ff0590c5b4933e04554105d45810550432842fef0670e12d812852c10c50428211aff4cc60610c0a0105142148706a38b8660e38b8460cf061c4d14a4c772c26832bff3444251451fc1bdd358138fc113843c8d7ed20c12b010501a74d89070b2601a8e2e19838e2e11839963fb6e2426fe0da098816c0c8af0ece1cfca20fdc8094d50593d7047297f8e2527cc5a430c50516041fd90a4156140bfec9c018c1258511866f8885fce23a8213d493c1a88ec0b07ba56c200470f94c006a5805e6408321c340a0e61457047a02e044c4180c874d0a3d902862c390e090ffebcd2240f01086009f0a1499ce) (b 1360 (p 1328 32 0x1bbd902c401420504026edc59cf09f5e328698239e29a08a01030448a3f822cab302099fffa2aa01030455a02f58a2a0c0bf3abc0f000a42812e14b76c103425db8b9bbc402b63881aebd34794193021d5959e8c38b35d50b7f0131020a811e01ee05ec9463428313b438b31d15206bccbff20605908fc95fb390d4b6ec284e08a4d4a4ca705d0a8a9c0fff1511cb09031890410497fc2708012023349d41d4155260c29f84a1217e3b96a3588060fce5042bf1113e7de451f097decb405481020485fe641f37e15c96e0bf3abc0c25c0479f3a53828c3641e04882204383ddea29856681060558b2dc164b247f9c34c11eb00e3821eff398b1624b8102054d92e2cb81a409d85728b862937f82b8c80200c68318cbff6730309f5a218dff865100e74efd9cc08c0ef6d0f14c11eb14120ff5d7200257f1793181181deda1e29833d625dfc0305a837e15f8f7e720aea027a7776062a3c03d60af00009858eec083726382ff562a9a4a0e163c0366c28028c0979a64f94e0cf02244d12205290e0a017484a3f96404b7ab2a6e19fee12ac692b0a) (p 1360 32 0x3604010d8342544b42c98042adcf09600384c18c020b78b39c1679e9882404d81220c0085206083228b8227ff78a3fd619c0124ac24a08afa238638228e1aecf84644342f0bfeb18d5f22c290a422f1c5098cff5b4a7c4dbf946719c2b09fe2ffcb77116828e68fc033fc683879f184b7185103d4330e43a3a614c8552667971c40e70442fa923dfc520c4a307fe3227e759ea0a2dfd185fa3880ce088fa5780828f8d00885b79c25dfda604ca1facd504516023d0b39e108071604b83126e7a3269bc61284b3fa00d7862127c42ffee33d6304794a7fc1ecd7c33300431531490c11cb15660673c0682ff027471021c164042811828087fcbc131f840e76dc10ff4a09c7efa70c85382ffd62822a99aab1c7e222c2ff8da2004250c001c7c62fed5504e0035a0001013d9a2b7c270dc69a92303bdb43c5304c25f771373c8b3f2101248ac115904f7c912ff4d32245471aff1cb5181123f347f54d2cd8411fd64b60454531f170dfe5010f2901387f41c00708a1d11080ef06534355260602bf151387c89f04fdeca40486f8cc5f8c2bf85230dcec81aa2c057e2a270fb883ea26fbc89a81d8020037e5e40a111fc994e09b1fc001203da3dfc2559d67282c1dc2318421f867f167f400ca32f4f359c2ff96a12bc652bca)))) (b 1488 (b 1424 (p 1392 32 0x25fd90bf18b46179080bf22241e318241831d55ba72673aa6b7e602c82c804029640a2f8e388824c19f5f8004630c9fbe3921205b0298637fe20c401306a12be608ab961209b02d191fdb96af8a0ba4b0211f8a8951e049a22361ef9101e82020be627e1f80084a21fff98a6312677c2308c7f80061afec0394a8820a0898cc2a189d049e2bf83feee8087a48084212a7e608e994947f2d412a4f0cbce9147e12fe65a83582282517e2a3a1a48e108dfa208a9969332303bdb43c5304306325f45f147f5c8e0724312ff2c52431c1145158684e9f42108fccb490fb290105d0ae3cd3c50caf810d70415c5498730d729e108cfa4ac04183124ce7049dfc3b4d0419d9137f0430773581ed4affac820ac2cf911f996a0810a047fff4558306043c93e0ca9ce084a128be267cd01245cf842999ca0867caff34824f511429f341fe8183640d79a969e61a22361ef9101e82038e2e11826efc29400211a824fe45e09c2ff85e13ad552c6077b6878a6084bf384a1ba473f84b54012804de1dfc27dec7b65450bd0c70c70675d00034c71ef0c314745560c84c7c00184631887f79289b0c9f0e4e3514102140e30a045a302544001a64485ea8c1a6e08ee118c251fd7400d24f1425195443c427b83ff2a4652c0a) (b 1456 (p 1424 32 0x1a3d5337f05202f41d0a954e40f61d71eb28ff0551078fc11f725535810cb24bdc75fc15c202b2b7f3181d8aff08eff20aed08a8b22ff5395133bb040201b50e1022013d7f3c25c0bd074026155f358d04019d0c304104a5feba452470860fff44115f59890afe64fdc85dc61aa4e226009ee66b5147220e58122bf881e8d1c1260429f39c5094e8047b12410043c527ff6718cf4040fc50f539810861c35711fbfa0430bf29816cb741141277f1cd045041844efc02777d36944888ca9f9427f8fab1f4227fc255b4a9a822a253fdc0073e0bf9308aff654a8a0fc122261fc2d094a3e7c014fcf33d459c128bf3442fc3008406cdd2430cf15160410d904a3fd7057bc92c3eeb4cf6041c30e868861c3c08c5465e970250822eaac370887f10fe2bc0331d3c34906afbc6a2821b8e61b84e56fc260fcb505001623c09f132e1083e0c10104ddf8349c9d4bcfc21480070490410df9447fdb19049810a434b2cff3776690450858fcd60538dc60ea022e34f952058085420519949c33bf270e488ff165cd60257c35f9ea09e604d21bf8a8786ea53079a022606463212fa440339a5e7e154032a9230423fef8299ec0ac4bf8c20ffc53ff5f5ce7404ec394866a286bb7a00fc0642163c023b846b0847f2a4632fc903b4248553026009b8c392a4652c4a) (p 1456 32 0x13969fa898229a01c3025801141ebb8a086ab2210a7e5385e9267e222e22b102b68b1f385eb5d419471162e3f2c204251f1c309132fb471c515660d6810204c8d03f44120205990949c9a2e0a43e0ff90c0d3ef6420208a0943fa20ae2a76280864abb8e1a4c182dde1913fb2283e8450fbf98c0a89be43fe8a81ff7d0a265624787fe6920639e0826e94023891fa05b03b407e79004a98469167e6283bda4b3f9c0028bbf18e7f298a982dca4ffe00019208eba6f8623fe1ce2a4c7a639669f50038c38fe11451ef9e40feaa4c0c5982467e276e82083dea29ac1867cbbe8c3578c609ebf8a9f8418a50c0fa1be78a6b0bb4087e6240888c083020dc4a9ce0c1561f9e1121c10202edf98e0c67b1977f080cbb85bf1107bf9ca0e9a19810509fe39fca528201f78847e4c79d086be58484c3cfa083893f192bf1c4290c3d019be309ca54545a8a7f20fe318d4458429fbe0337da52a2a09b9642ff060c5911a7c58c9c8ca9ce0c0e316920ffc85fcc4e6c02547ca8282fabc37494239fc46f9a2c5043ff8621a41550c6077b6878a608002c42812e27d844c9ccc36e2cf70c8c0ef661727bd0b7817ca304010b4354857f1fbf009da1179a91849f02669884a92116fa869bd80d82581ef30f79440ac61a84630b7e548c65fd5214849e39465513004dc7b2a4652c8a))) (b 1520 (p 1488 32 0x10b86581ef30f79040ba08a0967f8220559294818e2dfe7b42ec085b623823e4f40f80a0e0a4a764c02be9822a0ca8056241cb7663b600bc69fb76132fe42831c50009f67032208541766383009201b30c1f0e7f298a0a01115f98383702d07eea29ac0c888fee3afc8c609d887e3ef9c87861341aee96189ff8420208e929c92bd24b2182fb2c1c5662438202f9f90e0bb3e0f181300c755a20409d35c584104154b14bf0057c11174049fe11592c504b5c361814b1d12f1f7148143bc0bcefe61ef20831303e503711601223f252f3810bc3be498248262fe2261e838100e7f8a6302ca20cf85fee2bf841e9620c6a22210fd8c897e1ffb080d846254a53fcda598192a4b008859f84231866d28618ca73a540f13000091067429aa80d6a4e8914e2073e0fff5294869730214d91c40772c1ec51aff117f0c510604506f0422aa3351595581e8457ff44c218e71866f4a428107bf0f7eaa825bfee39d7650afe1784ad0d723628aa2837ab982383b82782ba299ac09747341a94a338368876259a30fe1861821206b026cd830acc0f1031060546f5d9ce09015085e109feb18cbf8900d48e0818502194e21fc25f8ca35c0a) (b 1552 (p 1520 32 0x3d061000489820a63b29c1ea04a9d42f015f21c5b20491fe1c0899808c02469c38b39c14511cfd18c10d780a87928f42dfecc507b4cc40047858094c2c9815662ff4314be2e8aa16ff65a821a9c00900c1f90a098bf09201289811041f0ec5e09da14fc6524175a4e3f9219b844608c7319c41f8435496751823c96690838f9c16e1a05388bc7be99822b208a0943fa44e408604028fe0be2a2d1893f824e7e10a3ee1121220863bfda0d0d937e0062228f8825f5020a9120ff885fe2320af9b480c33b228228fe286e891f9c98456e4aa282ea8cca261fe3084845062c22a88420a2f8e3925aac0861341de38e7fc62ba28e477e81ccb8a882fe276f953aba8abf672221ff8039dbe4000eaeac40df877e8a1e6823bfe0833822da08e0ca6aa082d9a8a8c1f29d98900124858f008a894fe7143a034f96055e0ef9e80b778cffb6b360427922c611f50aba2c09b5a073a024147810204fa2fc7386042812e42ff2c2640213301ad35c1d06f76b4b5087bfc96a08f725c83ff700991014385aa2cd704fc04167ebc7c14043040a804c5fe24b44210517c71d5318110fe41fc9a03023b9e8538a633895f826a1f50207982038039d25c11dc2318421f9e231abe469c65196e9210640104424467d8c21f8ca35cea) (p 1552 32 0x1004dc2708a3f147e6c0d75ace619fc2bf8d2559592d7ec598214940127c2234022187e30cd5506434b9512436c47fc34c21ad24f679e53634bb3247f830404b5f0217096e088710b4e1d907f6a24b267e1283ff455f16b428f02a65822650b1a0e10541768b8f1408102537f0524890947ca98e1cb247f86040828086425352dc104504a9fc6390c03304aff10cd6048070608d070e04bbb962430e20d2881729b8a2dfe4a7e2278a069e01230101059a28a9302b30ff4a0d5f02425f880d09ea72829861c238e0ce0c7ac251c294a5fe820831aac332c77e5997d85bc73076057eed6439c1ec4dfcd0ed3985281c1048e0480fe388d37ebc59ae0de071186982282283c93e83ea0c6a22324dfe0aed62c20227e2ea6b2677002629167634024cc814b7debd132df94e09e2ae0ce4dffda610210f7f98c0800c741af0377d8996040836e7382296bf82be60d2984085e821ee7b077506027048027e1da94e0d44df8f1f2394508461b155f354592147ffe642810c00982dcecc706071cfcf4480550438495fd91cd0011154c100e0823260473497c33c515d60411411cff1435807407138000a60453e935159831c49fc50f51c51480172654451c1bc7351558148ee118c214fe230efe51d8072116729465ac84320144087e1b8c1ff84e17d2a18ee118c213fe6318ff020d614ece12208b0162509c37f95235c6a))))))) (b 2288 (b 1936 (b 1744 (b 1648 (b 1616 (p 1584 32 0xbd040109443ffe53452d8b287f3ea00b6d97c86241a10e040812fb4c83260008428020837eed470c6077b6878a608847e83f913ef632021f4a0c847e0a723c0214181020334126a5ba72663833028713452931dc1108fd07f227dec64046077b6878a60f8045e7117434490ffc194e18c0ef6d0f14c158a3f894ad488ff1ad142c429f907f1a2b28c0ef6d0f14c1137e3237fb09493f95a9896b0913a1c78397a022c3034240460caa0e08c0ef6d0f14c10a6c7d7ca0400670286c5460c48b41c167441d42200281463431d7c0549341d9a8102684e3ea499fec24f9b67187e17a6a2dca37959f804a16e42ef887bf9ca2a60c22107fa028201c4ffe08af9cc08c0ef6d0f14c12d50cf0610c95fedd47bfcb62d6207d414c44477c3707ff000c53f84a51d5450c42c384c2fdb4077241461fcc605d8684a1c8c96fc8250efe71ffe7a821260a83fea39fceb25451c2783ffd7157f5459497c96450df9cb0c15181f4de0a01181deda1e29820023ae08e0cb58b1f9040c1920868aa9a79d61922b4c) (p 1616 32 0x544a7f377111063c093f79d34501240d0bb1c0af8b2616902f66b8208a2907f867835924897ffa6302954e932cc0ab132df94e0e21204588058468f061c0c907ecf7062218be108a228962d2841a28cbf69545b511430410046fdb0c70cb0c3842eb7dc351b1d411415c83fcf21a9c20893c41ff9418994704505f253f1832d63052fc09c11415c5518506944a9f204192020018b0f0c7ffe7b86303bdb43c53052969fdf82021c689a2e4a7049216fac963c73026e890cfd19fb6a9862357e1182229866748c4b0080d897bb095c4295d52578102066ea02115a39ab438339c11abc04c26f4b322803d1a3e1d1415a86e088ffc7357581190003055142e030d959812431cff20a46f10b1076007611d14595147e41fde92ce274902b6d8a26fc445a6ac964867820820824dff0a7a6008220feaa4c084d1fc3c441ca538c003847f9843d4d430427908cf3fd5a416009087f54d5250490ccdfed0346002613410c30c54d16249117f048bfd50530b0b414531613d871107ca05bf04bf4d274437f33057d774d4406424f30ffac41090854fdd14d4ce60c28302041e382f5bbb29c1e09cb0a7e41fdeb1b4a227c56f84610f5251c085025c889078cc022f10537767b8a1201a60e61024122860d20861016a22aac0e748e34fe146016cc248a05c0871921869aac086b821860be89218d5f905861961a2b084982721ce1865bac)) (b 1680 (p 1648 32 0x181deda1e2982168aba23c40006086052e3438907ec5a4ec8c0ef6d0f14c1091ac311cf16010cfc81fb710c1516010fc55f1507fd14169048bfde3c414dc4c123f5c115f3d83149ffdd48cf41240203ec1f4e606ed34fe5369311206bf9d66a82492bfa827f444724c31a1c64e722b8202ea94b82fc0861cf1119644838ae688f4a54a89061f59335c333bd0302d61601181deda1e298224e8f9f8d248fd6428273fcc333729e8d7f3acb567321ff05d08900208019344d349302efb0d56645b4504a7fcb0fd24912ffa472ce60730572c77fd80011c11c18c5227f1cb4587315fc6d4868f9b60713202b7c13f4903180dd18ce12cfe39847f28fe6a8320d7b8a8957ea403667f9a80910520e8124001001e0d789160ddbf45cb4afc421f118fdd548407c40b6e126fe1a000608453f8fff41417412abf40906b0cd2451fd10457cf607334adfcd04600f0410d90e31fff3d830c7926f827ce609f060f28c1e840d0086009c2508de98a5630eff70941ffb2a0b623ff0db728d935a208b0f619ec1a462c2421286f708ca2ffe6450da20fea128abf5b4a086200a82483cc223fe18488c1975ce4822c35864821b6c) (b 1712 (p 1680 32 0x14cf8088c248282ff0e2d7d55a6c775018a38b084b0328621819cc060742e09443218754017ab228eccdf04f1dbf0055c114948c1408051fc1159155694584849fa9c63096ff18009194775d44a984a30fda514b0fd273f12f1dfd6d6cb604c0f2ad4583c72031b0420089be4d070c118129ea0b07a899430eaf9339c1150701be0824ae1e0103d517128fdb0ecd442cf49047d433f0afcced944af824d83420cb82867048c2073822843801e2082f961aa6303d084252fce9001e31f45df843d09fe9282816108a9308a98688a7f92f8228120e4869d7382620db322257ee808a0867f2bfe340ae04833d00c5fb8cf55615f0881181deda1e29830af844083028c49f021ff13388cc82099c38b45c9181deda1e2982425e53f227f11fd215faeba4db53306d87fa5c0853e34832030448b39c33107010cf92900075926012a3f2810fff10b12107d64b6042c041df8bd09fc78047ae10c89fc32000c228114089f15ff0654d859c45bf8ea222c29f857f596616b7a50ec3d094b1694396141a7921489014048004214183032519306ab82186b821860cb58aff926841121831820a69e6f9e18a2b8c) (p 1712 32 0x167f926eef8708ec2825dab36811c898f008148609c80cc0c3e49e808e81860811036915212c218a20b2639fc231541069c34fc3b28ea1301925e2c0a051e0ed008fcb228ec09fffc4915b5951d1dc3a51dc4e1c82a4ff2488083136477361a6c6888ad4583d4a03a21d243b50a93ca9e1839222f1cd5180a00724ff8f1a060a91403a9d121c58549c58c10ca08bb570c960409c91630b42c544a6073816a2c28ae4e38960067870ba48a31fe1201a2ba808c49fdde38ad3075939fe5073f060519f06538316b8441c6de11028fa1b3ff88c082348398515c15a0bc1d51198301973221112419e5fff0e2cb81d6943891a0cc7603904aefe4d58c0806b452dc702e0ff132de8ae083e4d1828181ed8f0187e0f7ce8900e0437f8c0e2c3fd4624d94e)))) (b 1840 (b 1776 (p 1744 32 0x35b85210ff65208df68cd52e3932ea21821684085065429ae4903fbe08a2be2d7e789704ee20867b03457e683785811e0ca852dc3052c08b9abc18ee0c306dcb815e33820ec8042e6613020644021ed8b0fdc10e5a0cb94e7a095060468242207f8106256a11e26599469b93bca19348fe128993fc62efe3ea086830a05befe265bf15c107c6a5050303db1e030fbee4aa1201e408fefe24887476549d29c2f1e105804100a12aa4c0e1e9045d08fe21b7b10f9660c42520fe91091fc83ff194a0823e0a7825c2bd90e080120ed8a00eef9b25d6e00d826aa00820644278e06408012e044830f5c18800142d388f198d59c115ff1942c01511d584914e1fbf17b206d43bc715761c91572dff447c79049604a8f33fc54e6084df2503fe063aa71201fe1101077c02032b1d2601303d44d00151a521c3f783ab893faa42112fec61804e6428ee090ff92ffe3b0c0be09268a5b2470ad0058437f8c393b207a951f842df85612ccec816a) (b 1808 (p 1776 32 0xbe30485a2b46744d221b04d42145ec2404014afc88f7b11154dfe0dc9200757311c70610ba8180cb0143e68486af50503f10134b989098440a022284ee1432673120e63a965dfe396898990488bf8be9ec11899fe009296b90dc26aa5c82c0c483337f851a84c8131c0acd8110747a2202440e06a4a0bff3b8a7ac217f18e88e19ec08b92f5e8b07a66d9031cb70c980f94809261f1a411b83c09634500469047d32dff89224c2eb421cd8131ce4dffe0a780199839d026cb705133ffc5fcd95844fc97dd2d8853e21afc4bf95a70c4b5005ea59a6a49c03bfe196c283e7a0100294fffdca50789013397820440809300927f7bc460dfe69fcb1094a) (p 1808 32 0x1e60c13b80c07a1bbc3327739828242b802866cd60dfe15d3d3730dc19b8140203add41c03ac1a824ce62c2920c8229b6b454c22c02382fda60044920ab094ec82aabee8d34454377c40b7042f48481498509dcc88278e1107c30641c2060b06e907248bfc66246142127960c830b04ceb4240e56ac5c00482b0e3c079eb27e623837806434f002e03526a871e01cd0c9d0e01d000121b170c012773261743fd9a00d803803094e1db05c316f0511ec009c0006c5f331d38884e))) (b 1872 (p 1840 32 0x7aa40529802217251fb0535f906b8b2b881e4d21f342639131c26993e020400337c4c70040d70434c28040481472ac41ba38f08998041a06582a4ee6443807b0838610300ce830bc914043fe5e09885ec40b71fa60c828414040dc918340e1e210ffc6920b062853274898e3c8b76eced1ffe428e0c64a0df808426e8027e66380f7860e8180c11ec40980c06b200371019c11427f060b3caee204b8719147c5e9e2c017741d049dcc68438300fb8008913e6339ad02006a8307218110e4c0264b20400ac20fe3c19afe683817a0c0070297c10bd509018428dc60d4384774004e2639892) (b 1904 (p 1872 32 0x346e270c607fc3bb94285090720068144f021c36242c7ffd129b38d7c220880ae40090e922285c28900d2dc071eea6a42f9483c4152459c0d4a207f19839ea182971419041fbc48923040683618181fdcdc5415bc4468240d59011a8922444a90e14e879245071c2ff21be680ff793341fbcb43c268d06a7f4223b8243068330728a071105dc89ae3abcc0d5e299ea73a141ae01d18222404c10ea5d413d84870c396c2ae04800142099497847724b14e2c4448532998591389048ad844b76887022093b98d008e10a06c7d418fde128cb71cfe52afe6828430300bdabc3070) (p 1904 32 0x4e82001f863b880f0eee9e90460900ee28a08a7e6338e25fc97fb4d2aee201fbe52a606a78a9d9b7e3a46fe0c0ac11874fc055048b3121407e19cf648f08c123310a86120906399660117f1a03051103439116035cc44f6202b8b1dce1aa27b101dc308510e861203d8538b101201d204140038001b0b7326015a8143581814ccfc4270a7f13a54a1cfe5ab7c10f40414245dcc88766b050082343478890d398987269c4880e3311031c115157e6c07ef1d01d1a0c934a7bf0eea040270c2b104a46fe19c1713a2c2c8820dbf816a19a3f986eae4d0a1cfe52b960c821e692bfc1184e24483082b998e))))) (b 2096 (b 2000 (b 1968 (p 1936 32 0xfe9870c731d704a30a28eed1e214154e1f137c688880f2513828b41c8612430b02d5032231127e22253a7690ff00f02b883ca20c27582815e010af4b842d20fdf31450b3a2ab109840c02526b78680816e0184001c4e0f05f58301bc61050c3061368682ec2121c2160a22002c490c441e6bc1641244e4713f6db0d4f844580543f07312f04fc6205a23d16dc43050533fe79d17a76073f96a0291330be2a83b00a4c4a0e060b164407380c17cb064180357c3417cb6c2872c19041f4864004494049dcc98343713934e0b0) (p 1968 32 0x20b580c6a122fad22109122783906d82e6a98043a1068206c61101846a8500c1e4c10aa6880b44b923e397e46099502544950a3709ce00430e40fe41be6d2138a03f24d220f63df50d1e0643801e234911160fa6f098323bf2458ecb86613ffc40d378ac0f8bf05078700067369083f10e7f8438500cd1f4f0702fe05c347ec220c410487d248203b9657794881069dc0438e6c004786240206780a0d8012f520814e29856308aa9e4477068e4437288ab786841c8440081308a0615a065ce00384c1d1a34029bf804e08e1858e4083688d091313b98f0)) (b 2032 (p 2000 32 0x853d1b0703851a010907f19c0267ce32ec06127f13945b20be222c84eaf6801915932c0d02804db8b109059ddf80420b966a20364d569ac08de10500d44195a0d604df163e52a63db801160570b9e575098c3420b3d84b7458b2148bf063036bc3d91dc3f588271e00ab268ffde0875a203b330055d25bb06af10c185bc1ac061c622e797d410ac308ab092e0d20806e680c282061ca1ad8f01f2136437241d6da404706f60c831c495fa1db1f341ed94e0cc0621adb15dcd064702648a1a10110d3759260597234201c86c4a21c4efe2b05e5de361086f20812e) (b 2064 (p 2032 32 0x6c093f211cda0f0e04dae43453308bfe20d230860e87b6539844c0441d428a6b48885040267f84384499b3a2ac16f1da0190c075cdd64485cb10e2c8735e7a802069528080f03f3419179c2504003048698c883c0b5002a29368408726fc1807502388381e91009c10e1d510000c6a8c64b8ae3ffbab055f604f79281acc8111046880d00802a3fa6222c8d0abf81cd0705610760230129a1e00263581c02aefe140f53d0652909000808e612dc1043c1793370116226326016c4f17207f1446837c461d18ff398881c0d63fe2938cfc0a6848313a86214d0b0e68320bf830085b2b786a10408bf910) (p 2064 32 0x4d9f04404112243ee205baacc042004805500de44d284200784383069648b1e22023ead9938241e253a14632e0104138248bb3c21b8282b758a644a7c24380c13144a1c582b82e44d090136027040b7c41b966989e684871343a870fc54823b0e41005181c0e4dac2504ec8824c303072089438f0264d2960e23a8ee58313f4b9700e14188e539a3e7ab161e90212dc1442dd8a8e201c2389203f9404512871312316e6b6708c2af81fc238b6227fae3e2203203a83002403c4000c7a330034058f1e7d69842f35a203ca420014d070)))) (b 2192 (b 2128 (p 2096 32 0x87108c0e10a16364c004e00e4440744abd633089d193c894e35a00000a4dd93c244a7361c1824485be8e58230ed3f329d2e10960200cc030e440e060fa226621e4ee64427fd0bbc476ea8181751a292b10af0e531d037460300f7230ec60905ea907f188167e42b2183d11a66c18269009411b089ce0216491bfc7bf0a3040be65b92c3a048f0c5804011c008b033b363c12ac9310ce1f587f0a49031080221dd711744f08ce0e70f846083691f81008aca8f06bb89995509075dd1a71120b14e5b2824181119c8470c55a018e6c45819d6b01013244610c253860a3330044a220ade440364fd822b420f2697094e) (b 2160 (p 2128 32 0x1ee0c266c9c9e343ac012254483c0d3c36fe70406805540e2cbc4424420088436384612de0a0996a7429043c2e14ac4e3040780c8b12cc806119d1840002047251101e1d5d7f106e6c38c16128580310f0694de2e18e186e91025c3fbc3a00581214728c4c0300211fc390f741806797f3142830a2f71029c1c2c41cc4248f4fb2040357c741c010f7903f906f9b483e8017c934883d8f7d4372271819b0bbc772401010032ef19c1d70603690932c31887dd0603f1000426b01603c306037c9f0011b016017c77d9111201394bf9482e233e3a834480fe105810a989105340898e) (p 2160 32 0x1ba0c562eb256a8842f2a3c1e46f831abc53a7f02eadc01944c15d2147b0c71887097581002b81bf8f00faee3cbad024c07e25e35bd9950e236f5f8b0e05490d834b050c881e1178e11b8871ba428e32b048a03f8c70ff72fc1bafb3e2142a03b211bc24033cbe91220d44fc43b960c83280c0f0921004fc24978c0f8251cb7e1dcba583c24482bf837145d69f801506a0078048810ee4e7e19c1ed830a01e23791234b018d09f8a71f99066838010f7220cd0b01c58a7c212007e6542d06223402b167e51cbf0096958113f898a))) (b 2224 (p 2192 32 0x37c189c2c5718630ef831283a8c49c88a1230891018e22a04c72233841a6608305362ac12eb1e48ad0b2308ee23f8270c100b237780aa3830616aa41ae6c60300d21b846285074c1a7d4192a927ccb72752cbd05383fe8dfc8337507fc1b8f12c800a01afc340640363e0338a09f30f9460ad83bb80780b00ad3f16e1890183c4800de10b02b948006f0900ee0302c38300ee0302f2c19061c180528261c382c0c20624528207fc301f8a71e0a1c282d83d29884c38d02f2c190c359f04014039f8870b83acc4a184c88f0) (b 2256 (p 2224 32 0x2b4a112156a13a248b417f869ce0dd32ff831180c601684b832dc1113f41c9c05c13c13e30c4ffc25e036b04704fc401a13432dd69c0185ed67f10800ad10a3e2cff8c81da86047230cae603c83f926bca08f81f34240e6f1b06fd41bf0d3a11b9661a7c11270e45a0879562e423cfc442bbcb90ffc39b0a640957b24b7438303f1e75ed2c15c5e326bc344e171ea48900f98302818050d8968b0082468000b828968f00f6b5839c230b01a9060de0413080c625c139880a01181c0d0010230ee0aa488b120109438f0a9e860706e4381022813c8c6b815c8583f8c58718e6107094268294d8300ee83008ff2a0cd890) (p 2256 32 0x2934a32242c73c184910204f060218309960568d5dc10005c2cd74413650c51fc5043263349782047479bc32dc6043c5babf44807c00170c0a30d0a492f0fb9b00860629a48f04913f05987b040fe432160c8e0c621ffc3a3db24770d1bff7c44b034f8846f94a08381b7bc000c2a86c6130a9466d41076d1c775e030681d477b60e090041b426f275f60c7205f223b28c101e20c9d12035d3527001409e91e0f005208f7fc61430cb04506315ff0611c16d260b0d4d8092a90c4e910994bc74070024245e8612459fc147f1040b04db2c061b207f39835f4c22178105d50905c060d03a93bf953a44b6ba0695c88ff9ac2802b4428f8b3fe32051a925dc81961d082530a49ae5b6631804501060a1cb9818088076e063a6e)))))) (b 2640 (b 2448 (b 2352 (b 2320 (p 2288 32 0x59fc2204010606c420d67f0881005a8031085515c22059100710c100445ada5c4204013f1683059ffc6652188457e15c19b185f0020891a0d51743e9002d81316049dfe5b8a2009ab7c4a8d2eb428312de49ce066c5642f7c600321de89021c2bb8e8b9800d2021a94cb0532b611ff39974b4ceea080853d40d2496e084a83f7870a0551a06143907fcd77d81906120c8a2e931004638ce2b47cf88dfc0bc9de1e4d7cc5758022a0c08b059303f01b7460058d0cc173f9273961b8905f7c41f9463587352090012fe10ffaa282a7d4852094bf1e7e108fe530044f818f304e5485ff0a7270d46c2aa8180408f0e3480ff0933914d8134926b82207fb950f9e62e7e663861f844d7a08) (p 2320 32 0xff0a0a4349d121c2a348eba044a0013e6441e8c705b2417f1a41380d806398fbe2667fc874091f822ee194c0c842c7c24e7cc518d6128423fac27087ff09c373876d28a0d8def607021c0bf925bcf882810a4888e34013484f8720a2ffc10613560c71de5cf103d27191e344922050d6416f312082a772618aa40440110dfcb70a951bb204a2dc7e25d18881a041a5540c046a41849240f68d939cd551c3c19f95147ee1a6d544421f648009fcd4ec5cc1df1d9389010936282005d104d943147f141bc134345004467516d3dc63470422be1d6204b78d1bf8c72d67f0881004b7b178167ff1980090c60103ba0748309246430937e40c74dc34c04991059289a1e04c58c1268639f65ac0624ff98e1a3442316448b01936231c9ada643c71244ff2dd20d9e8f88a38203170408922802010c64b8a0920e618a3ff268f00428648fc86a8e6865b8c0ab4ef8ae04c1d218210a498e)) (b 2384 (p 2352 32 0x30840e38011c78f480072c6d39c51c78cf920cabc8220520e38024cff1822825aea0431fe382da0c69b2b27c00123a91b6f24b7cc086025f21c0d12688818ce10eb564f83805eb07c935c3041d873f019d1a0163c0047752487fc108d0af167f3981353dd42c3f491a0f24741c3330d4931294d821b0a49ee1e6ec66a840614202aab4b79449a070ee9c18274c18e5bc6141de0584a26828e4432842e6f000c5008361492ddf36341418e2b825009a06feba50510185042b3443dc33cfc19db65c106126c49b2609f4741c116c46363bb4c873615642926bac7d1ae4b9502040850ee639ae0075163f1f7f14104304bad71c12c10410c1141e470591c1057758043206b62e5f863c09ffc91d3e802243c49fca60c4b43ac884819d77c0b0094b853655ec92dc931c5b4711c1441cdcfe0000a00338b68e5b8bba00183a7e081a888e4c063aa5f343018726943898520d72a300c86039e814d110) (b 2416 (p 2384 32 0x488101c8238b00df45a7c5458c38fd1245fcb50cbd72ef831b197011a3a26c9ae2d3d0505870464b8c8646398efb43ac884815c0c62cc05122c0550648505c0d95648807e62028aff4184ed81814f6a0900848c400b224980c3810e36b771a31b80335639ae6913571f0c0c741081324a913fcd70ed02180606836047807bb6148283cc02244108160830936a0682831d17040430366c0494257c046e04b83c3793e1018200f69c929d5e9fe0a172b57870e0170d80a01060bbe011c15859e198201c581881c804626c94e5ec01d8098725820d14de498e38437dfa48903b7ae8d855aa38d01d70dd97180684a856f24b7042dda2038042595d83001d22078044a7a97c60018303bd044d7f31c09747bfd5b247911f946) (p 2416 32 0x25e907f0041489b2438b7cde16209b0189609704ef50654f8000e4547205b822ba0737e4aa0a924970c4a382cf31100e4691bfca74c3782819b87a1802413019f184286002098520670764184cbb64284469e2020fdfe1cba808260c931c35534667de71dfe97893f2d651256b17ee3c39b3e084097f24e76c8303e81484da9120451a371cb70f991136d7970688084130649ae1a0214cf27038559221bf983209dce8500fcc190c53ec263068b4681e7a9d0a47b20b960916feb48411d24770c841050084819c7b20b975cb21412b3806e32b02c3e60c8a04d950344415223c0652b97be08a3344048251364d7172b04b90ffe40412c6c94e)))) (b 2544 (b 2480 (p 2448 32 0xd0247b89831c7794c01de15ecb12261937fca76f20b9baba50814625d3ad2dc2969d0ce87008eb60a9701bf8f8107c615008ac9018d9000a900a39300901fc32b6a54783800a9c72dd07039a08e24834806424c1a768e3c0e3a3e05b6240265a4048c240201f05131230ce0ce8302898543ce09053543bd10c98dbc64ba789064100080477a1648eead9e344370c345bfa2e3c5409467c01066480470070fcf35d3854b0100717e1a07980b1193108c1a0307b6020964211e0e6f26010509e827e12415b047903fc689328db89b25b8dc14e2f3060c6968d5560c706617f31470d342a39029dd8ab90ff92101b8e383d8a24fe730d1d43c340400e8cefc98049bfc16d3cd07b253dc135d2c9244ffd360bcc17b7090) (b 2512 (p 2480 32 0xc061032f061cb2cfdce231fb275747a051241d0747f062200716ca90d3e5c19ae0d214fc04416d42e312141831a711c40a0508926b3860c30ec6341a74b64604284e7f35d96850082f29ed872e61ff29c23da7220c4180511352926382680c504887014262c985e741804c020dc8683720c7b30a1c93ff1ce75d1857e6f227f198111464023bf1601869d0a01745dfeb0cf04f44250915f950233f41a3da4539e886c1b5831ca70e124324904f0553432c3a4b0002d93201470450872fc38c11433e160484bbf838056546423048053a1b27ce831094f250462ac739c584ba429056c12fb0a055488400820639aeed415349120106f501f2e74e5d11f2491b90c06590314aa1e017443fcb4436c74412ba26635810217b11ff518d3d51459b171601ca954ba3f12418c825160f09000f63b224108a1f133fd6b52508ff1584239c4218fd2948d611f971a05ff4dce10a42128474a8a0eb617041c923405d661c1800fce0612498014b2428d3e3c68160287877f464a0e) (p 2512 32 0x2b3ab296161b063c0649e3fa84cc04a6f623fe5306c0cb6040d2c4c9400683c0230d80e120689001ea30b67211d05098b2a07ac835061c82003c232aaeaa0e060a020405066c133ee17e1c2641260f61a9a20041031cc71ac581bb87f18d01c0a720505ab219d22079a0608b0b616075193e30e014b058d052c189d1e0103bc585632c787426c08e8524e7330c211228db0d00ab0ac3070685fa83318d802528910d827c7043c36d418763540d19273a21c08112cb19b6a0c41b9c3860001268a4ebc0287fcf62d1d03160de94e08d3e510650d7e1385613fd63d8abf28c6b0a70c14fe118c75386a11c8a5ca21a0244171e8c220dd071fd97c3986794a690c51c83fcf63d6738a43d8858039e41ad810b961b46130081141569a8474d8399348d68e7386cc51aa80e087293b7c92dc5164293f1dbf49b93273f299a322b43e7e19a18c422bf25cfe7302fc20f23851910621d09855239ce0869f51122efee308fe368d1ba24a31dd3c03842f8447fb4a))) (b 2576 (p 2544 32 0x1cc2a1062c68310601161b581418e839636fe6873a2209ae311c46fe6373b428bbe9d1ad0e14fe32dc1191364b812017a2c68220f53708e4b86740873b0c5ad86084941a5d3d38e83917c70cd09044224c1c57c388e237f49af9391c2906a82d9cfc141c062c88771992fc384c0f1f8407228670102943fdb823c24fa2a91cd71d02ee275c8b009706560184030a24114e150480808599040e9e1fd3cd95028574100032e21e1b473c489874e3a0e3c642937fd982481cb83630e49ae05033202111d700b03a29c2e099e06012aeed12110984818049bfe5b8238f190da422b1a0c406721cba5a7251704135142896fe79d09682c8458e6b913b0295a7058243074b5558396cd1548e5b8feb06410b778291408129c9393023e0974b4e49ae2fd4191505b4146802746805191063de9b0680000a91cc704087ce5cd8f8028787368800d8725070b843f2732b6207f82ff67607f881e1258f6ae211786887ea611f8ccaca8) (b 2608 (p 2576 32 0x1cdc5806447c041425ac4c4230d81eb92d52a84804fc3a7478e8246c441aa8a80d5069f00d2d06c47807b17563418f523c3a92604742927b9e825554f83ae4c1c5257f96e08d220a3088524778d0a2f9f8721fb067c3c3368c31b273f94e21791d0b281225269c2601092b3f055d07205e9d26035d209e0e0317a4e9f0f0c58f0e6d0811d0a49eef5832087d75c0700cbc191e027028047dfc31c3343224001f05709cfce66c09cee038040c1e0dd8410278780ea1affc1093c0cb830ab214931d565113b2327450713812607407d117543dc820528f113f2c6c467f105fca42d825cd8ba23418200fc9bfe63ac9946fc58018341a656467f31c14730b80e0101012589113f07091f062b8c3205254ca4591201862c285020d3d123342083e26c9ee0bd26e4f895f06390e0814b242ad1f005091a6c29d1d0a4a0e) (p 2608 32 0x8848f324fecc21f477c947e380c6c042090394e709836097362e19b0efc2888524c710ce8505ea830a220199460f02911d846098fc92d91eb911c13e518786a012fcc5804805986ba1b02212621e467f31c3447b7b530d0a028322112015e2ae03c681edb80c731c3203040ec4260f1729ff9c9bfcd627c018068d3bc038062070281e17362ef8744707448e7b810e800c2a06c74f8b2e2548f0ef2a4949c30af0622785cd8f1a065877f4649ee14f40880764cbf0e9dda3024eff39c180bbf98c7719c6d9f56928c7708fe10b842f8447fb2ad0f4fc1122c0830a066af521448d41c1421180fa11241e40320c85561482ceb8440cd56c4e008ec5905cefc23067d06810411f512bf200604787e4916b1c5163249448dfc3ffd861410e12452e33659c1041137fbc784524d518196ad89c011d8b208d3c07a8e98c8d00ea507ff902b038098208a09209eb961d208638a2da2861960ca58a3fda5862821d0c))))) (b 2800 (b 2704 (b 2672 (p 2640 32 0x995862d68f1a0578b1235fd1927b9caa82807944525ff0d0012dfc8676300681a927429445e1f8f2fc490415019c5f3e6c6804cc0e49a97678680452d2c22b1707a9c2402009bfe6bbb647c30e3c3976b2c0a3021499ce084c30b7f80dfe949429bac6f12fe25b0ef18423f88201ffe338d702bee137a4a61e0a7d1711be52024c7208e09e7e28193a4c0209133a1c17fa06410148088a1f0000080659259d320b03186567e0c68274244c31b0e49ee18591c7b4387e1b6091217d1a557e7b12d4488f69c88311e70492ddaa097362cb044e6c3bf1b0e49ce000e9b0b0385002a8d2603050f17201978b21e448818710f9fb64d3d171f98c88424044501859f85b2c695008104042ad12104dd2e0d1d90a0c1bfa2063a8e82dc48555ff8ae0ba0224db8488c2948e9300867198540b33e1102bfd5852084617fc81285bf143f38dd63b8bff3ac69cac51f94a1aa56328c302813c100c0dd2e6c5831a04389523c3bf1b0e4aae) (p 2672 32 0x178704431223631e114dc9e1c2482f4d20e468707afc8002ac3802f2d25c5be93c29444cf5502810220c784bc60500abc2809920922f88302c08a0014e8920be85cc0ec60b03ed9f83064e8b01ba07b48999550d0a0ac429052fd179023d0a20041925b9f641706f25b21b8fd91014023230d1fa428d3ad9209b26382040578024b23b8253485d66e9101dcb608f237f810810a83462c682358cf7208bc3a684a0a48f0a919010008251fdf220142b111551bbf1a0184077973e2c8005a2c78384006c3928b893fbe46497e2aa4bf262831142ff8ee0990e6dfab37ee390e1ba8cc2f48900a58674d8f1a0578b12143bf1b0e4a0e)) (b 2736 (p 2704 32 0x1cf2a9080900ef04819c0e003d881106ae04c4343a80080f0380f099862223088f02a4be900643f8c9599ffcc81c7829ab81fe39f98822cd114213c88ee2b9d4ce36315c17b4c9331c006a8c64bc6bb36786ee42c0aa72b00c42402bf2c700206a0c443ba40a8435a72c2343c8181e38ab01bae4f0490dc15100a849121919528ea1c938017060bf7030c898b8ed381c8260fbb1202c0ce4e68b0148b80170514fe78a490d64673745aa1c38078615603826a21d60d70f836087554b94fa449d477098fdf070190678881119bbf8f008bc3822189438d0) (b 2768 (p 2736 32 0x54f916a8484ea8188e30183c5471d80d8514003a349855c664403807970ec609068485acf58900a7a938bbf11080ed0aaf98b5b90e00460906d985198a180ec60f06ce0301812281e51075012a1857b1035c7540f8c0e0d8a0c248c120267cfb8879f5a41f928a8d62619b1f8ac0a9851986036e0d00b92e05e80195946325c3e275586b22b94c48cea8484722bc01b9b123005208bb4828a6b0b0ed213c273f15899c0603b1030832540a0d72102601035312023e8b101e05f08320e305c140f0ba1ca121134626c96e17874d0932581a03ea2107508432697094e) (p 2768 32 0x3a3774380d9e5378381d641a18400c013c35fc986788a00093b98d0a75405871200e0f10a834e434136b0881777a0d07da1610b0f848e1832e4de0a00b8030839736e05007e3df0e10802972a2405e1d34262c5812a0f2788e0bb4f0a048c11278f02804d366c0907c8849e0e0d0704ac9101c89e1111b18b028d0cf80381364771c078f70380c60662347842862c92e1d1a11c842c8b0080b8f72827e3d95925c776b3088c1205277f912cac3051b21e4f29c3191868fde2e1850620204fc6b8b8c6653be319c3064c1090eac60702b63e331c140f0ba5263198c0efc7044626c9ee)))) (b 2896 (b 2832 (p 2800 32 0x4de96e85020e6b4b053a181f0913fc0146621bc08060e367610fc4c2681823cd050a80c5ea240159a1245ff29ddfc0b83e10641e97e0a05ea06014f3b986ebbc52e1070a80846f9310015f8f0a86fea1486c066838402861c8d935f8ece517a3c44060a068114d6ee04c1d082530a496e0a0c7801c9ba044d28360c68042a1388380c93cd0703009250922b9e83415180c42007867cd050803802904b3738662d20c1808bf8b00b04e84a3088da9081100aa02c3870) (b 2864 (p 2832 32 0x940607200ae35aa2c0ab8125eb01010ad0e441af7028d462ab08382c8a14ea1c480df8615c10082b747802310b8413e10d03818a123913d68d01d918bef8b5e94a7225cb23048ae180a0e9b0e4c06cf10f5ee802fe56f28daa0c0f2c41a4c511d2204386a454bff88ab8e6960375805d79c06119e0603dc503b0959160ba9019c0e0ba21601597c06511e0d0300743503490987512603af577a63a6f10ee2a2925d15e26d80156f3cb704392648b708581e643b01b8765d6b0c55142b2438b04031f0b02486eb0e122d842c138161c380039c480a107468f0) (p 2864 32 0xb47eed1bdc63cf384900049dcc687e0a4fb6015c5348527ce9101dd2848f13a42852e9c9886f18d7298403003e04f08f00cf0c37c8186141850e13f18eb5032ef10511973161bb18142152dcdfc480e284101c293bc283cf1df8c79df1c8fec0480ce8f603778a68e0c0031b016117f06018c060383000519c216098d4f0c7f1200696041ab1123402ee02ec1bc42c1dc9548301b706809818fb36e0b029fb09598bf8b00ba81068196588d06713765e91160978f10a0c004073e06525afe440380197477c10030e048ee063824a9e1e06386b183c009d8049d2c40152a44987d10a23f090))) (b 2928 (p 2896 32 0x5810d51aa8580e11fe2a84808382c1930c9c9f45ef8b0da1bfc49f96a09e51601f1160af9e190e740223daab3a340bde2a542635023421206831d01e8161747931e0503205fc5ee8e339738a64b9aeb471dc63748e11722c0f0c0c025e770c1c1a300bcb0248916414803e9183542491e0c505ff6dac915db49d58c239b0a3a6a40ae2ee558d6f186707b8593a30487e83a7060d852c0f0de061c40c19bdc2377092ec00900f5c0480121fc09ba1c21788284400886f8901b298b4abc38b00c8016f870) (b 2960 (p 2928 32 0x63824457f075cb974a3fe1031d18004c0e7c550b207150827440c1c8d2209bff78421c915c101b3341654000f454726140550520fcb2051387a48d179b5d87839980a9ce910ba2d083818800040314aace97008256a1028243f9ac1bd88ff98c0c87e2e3306a04690f9f5d8893fc553d0414aaff2dcb73a26c94eca77c5700d301de870a0c4b792738708ab228901a307805cc505fea4c82489fc860ff40b0ba3c98d062d0981822b85a1cbf02e09b408506bc4ca6ff6d1c570d0023d4ddbd24686b360f3f0901847c21487d05c42362084923c358b970dd18582b4846388e2f2b6869ba48b00851a91025e86048bed930ef15220d28271147220044862cbf89565510d1956398e) (p 2960 20 0x1ac0c2140cb70185650c14bc818245fc8281c70754440d207148714f40ac0d0595278783f209cd1f630580fb857703815c60506ce9701497a6682c046c04511a44073a0c034400f8b1c5707ea0c820517fe84117a9247720bfd16e031c570c25ff8770285975f86494e))))))))
private def mkDB:DB:=b 176 (p77MapMask clauses) derDB
private def thDB:DB:=(b 976 (b 560 (b 368 (b 272 (b 208 (p77Rp32 6 176 32 0x241041889241041066049041041041041041041041041041 0x204344450404814083c000000084080000) (b 240 (p77Rp32 8 208 32 0xf0c76706a102a0a0a0b010101141e180c1e18152bb08b8d707d771f0b090109 0xebcf65388631fc2118c60584210844500865461317e0098c6114a4210451040548227e2062082000000840001192407c32c06c863705c17821a2009d90d80376030360178800011d9000dd80069af82882209052ffc10016083820408204082c0810408100000809d017fc10032c0000082082104102080080322ffc00b161c102041c3870000083020811dff8018e1820800001861820820197fc12c32c20820c30c30c204108518cbfe196104186196000104082084019fc0010120140902) (p77Rp32 8 240 32 0xc6c66a6ab1c14b5a8767d3f8c76716793d8a47e7e7e3f3023010a142f141422 0x590e10041f000010800000c00000054600fc01080000000008001015189be4428212242850a0c08100001820e000020c7793137c38512082850a241810200003041c0000418e9d1f83d87891862429f088408a1a3468d0c54a810204d85220053710760f3e061602121832321212120c16081a1836040a873f853398421490a5210a0490222157f0956b0842510c652884501441218af800000008018011124c05f0a242850a243040818104260011dafe12800018c2109c6000c00380056bf9423184212806000c0101c002b5fca100c61084a0080201806575ff2c30c70410410402c32c31c204104400ca0d0e8ee3e110e8381a0d068340c1108844721d02820360e010092d0224986be182890c18304183060904242070e10e93137c2890814285120810400003043a249df0a242050a1448208082000018e89277c2890814285121010400001063a7e02000020002047f08400084057c0000008705f7137fef58ef70c5fee26fee26f19e59037))) (b 304 (p77Rp32 9 272 32 0xbedf6d30a970c850261344e1544063e6a708b74d316f975badc8e490bec02010702c0e01 0x1f1ac97d7c0812c1a0041304c5715c4762d8b62c1b1bc2b0ac130ac1539c7348c574c4720701c0701c39c1b02c6b4dd4f8d64bebe040960d002098262b8ae23b16c5b160d8e6398e6378561f8261582a918ae988380e0380e036058d69b8e4a7c6bd7c080680104c1315c5711d8b62d8b06c731cc7315c2b0fc130ac1548d3108c1c0701c0701b02c6b4dc56537dce3bef8101c0d0b85c469713b6db6db2792cc6172589576975484c9e531d97d2dfb7f7c08b7070342e171188c4edb6db6c46232598c2e4b1288d76975493c9e4f298ec765f4b17ef5e5f677dd3765f677dc5f97d9df717e5f677ddfef8101c0d0b85c462313b6db6db2792cc61725894e6bb4b94d52133993c763b2fa5bee7ef8101c0d0b85c469713b6db6db2792cc61725895769729aa4264f1d8ecbe9739bf2bbbe022560701a0b82e1192e4a8da6d9b627a7e258c60b896129764b8a65489e1d8762f89ea4d4fc3df000c101162c3ab56ac087264c893106c69f468468d360430d162d18f3abe278f80826080a88c465920a0d060b0987c9e23018ac9e012789cb6073289c9e071382c1623119ac7697f06f815e141972e3ebd7ae109373a2ce880a8c897150d2231a204080810b9778763e77d6f4f80cad828188a62986e99a669984e42aee1d8761d83a118223b8ae7692e088462e8221384e298a651a9fafdf809782818b8b9d95abab82091b8e858e8402918885208ba192118684040402020b8b9e21df11e9f018230501d14c53344994cd3302c1b0fc2b27c130ac9f0bc092fc5f36c273b47b2fc0f0bc2f0bc0b02c5314cfb53e1ef80060808b161d5ab56043930a0c986026c69f0e84d810c1830b168c79df061ef80060808b161d5ab5604393264c09b1a7c3a11e34d811a2c5a33be1ef80060808b161d5ab5604393064c9813634f874234d811a2c5a31e77c3df000c101162c3ab56ac0872a54a9b1a75093066c0811e2c5a31e77c3df000c101162c3ab56ac0872a54a9b1a75093066c0811e2c5a31e7784c947f1df7c080e038ec62276db6db604099acd66b4aa540aa9312540807290ed724f4a6073e16be00041216160e565656020e3a3a3a362e3a0a42322e36022e165287fd2f21c3) (b 336 (p77Rp32 9 304 32 0xf0ac38160f05c2f008058ad77491e963d23cccfaa126b7495cb4990c32190c8a472fb9b 0xd5a78f6e9df1bdf18adcb1cfaebceffcdf94ffd33e9fa67d3ffbe00101162c3ab56ac08d1a342850a1c1833a84183060c187020418b168c29dfbe00101162c3ab56ac08d1a342850a1c1833a84283060c1830e04083162d19d7cfd7e010284c2e170795cae570780c0603058dc6e371795c562b1d90c04070000000002b83c160b0b85ca695f3f5f8040a130b85c1e572b95c1e030180c16371b8dc5e57158ac76430581c16000000000570782c2e17298092ac7f1f0102410030783c1a51289444a0a2492448c70513cc64f048c47a29168b45a2d309844a553082832192c11d2fefe030182c3e1f0993c9e4f1187c3e0f2388cce110b84410080404410230888c3e570425ff1fc0582704603c1f83f06e51ca394700624c4980f08e01c238270062bc618f70560905382b048090120240060ac158670ce4dd6bf0fbf01050b1717575757132b2b070707173b430b0a070b070a0a0a0a130b0b17174742f3e06be000412161606565656122e2e0a0a0a0a263a420a0a060a0a0a0a0a120a16165284f11f07daf8080341043586b08e62cc598b0be08c778ef04627c8580b0d627c2a9632ae4c41182313e27c2f89f0461ac359675afafc7c04080a88c461741a0d061f0593c9e0b1180c46012d81cca0b0984c26130f82c46233b81d2bebf1f010202a231185d06834187c9e4f0382c4603118045e5b3282c260b0584c26130987c1623119dd29fafc02050985c2e0f2b95cae1b158ac2e170f83c163b2181c1c0e070383e1b0b85ca6004b9f77c04038390ec3b13cdb36cdb04d170ec3736c3b13c0131c6308c9301ca904c1806018060c704c3b0ecdf1294bf7e020a0a2e2e06aeaeae260e4e2e361e2e06024e260a7a86080808084e0e0e2e2e9a1c87f7c002062c58776ad5873e0c5932e7c7853a84183060c19f162d48b3afefe030582c5e2f0fbbd5eaf0d9dc26372396c06771d82cf60f4380c060e070381c77018bc5e9b1625efc04140c0c4c3c3c0c0c0c1c2c0c1c0cdc6c3cfd0c114c5858585858dc0d6c0c5c5d1d0fefc04140c5c5c3d5d5d5c0c2c2c0c2c0cdc6cfc3d0c501c18181818dc0c5c5d1d0fefc04140c5c5c3d5d5d5c0c2c2c1c2c0cdc6cfc3d0c1c18181818dc0c5c5d1c510fefc04140c5c5c3d5d5d5c2c2c1c2c0cdc6cfc3d0c501c18181818dc0c0c5c5d1d0fefc04140c5c5c3d5d5d5c2c2c1c2c0cdc6c3cfc0c0c0c1d1c58585858dc0c5c5c110fc3efc041c140c5c5c3d5d5d5c2c2c1c2c0cdc6c3cfc0c0c0d1c58585858dc0c5c5c110f8d64bebe040960d002098262b8ae23b16c5b1615856098560a9ce398ae9180a0d8369b8ca328ca329ce0d8163581aa7c6b25f5f0204b0680104c1315c5711d8b62d8b06ccf33ccf19c6f0ac3f04c2b054e71cd2315d313101c0701c070e706d431ad4) (p77Rp32 10 336 32 0x5957d5f5a748931569480aa0c5b8f2491245e17d5f524405465a55f57d16078143612a695a54b907 0x2fe030581c0e271387d5eaf5782c6633198cc322f0b87c0e1705a0ca2871203c140a0502816030180c5e2f1ea5fd7c080680104c1315c5711d8b62d8b06c731cc731cc390ac3f04c2b0552315cb929c5608c890701c0701c06c6b1ad4f9afaf8100d002098262b8ae23b16c5b160d8e6398e6398721587e098560a89a918ae988460e0380e0380d8d6448aca6ffdfc0983b06e17c2f88f11e27db7b6f6de15c738e71ce39c4784714e17c2382329e9ed5393e09e1582b0560ac15c398ef1de5fd6f3f7c002022c1872aad5884838703ef9dde72a742a11268d1a3469ebd0079e88102c59d3bebef802e0808b161caab5684204086fbe7779ca9d22201212868d1a346a0c12219041162d01dfd7f7f0197c1607178bcee5757abc20231188c4e6f1785c2e170589d060b438201008040200e2f1796c5697f5fdfc065f0581c5e2f3b95d5eaf0d88c466f3785c2e17059bd062f05a1c480804020101b178bc2697ead32c6aafc1f812a00b838208982262bd8af666b928e947a51e045803e13784be1cb8536089872e083818664d8cd66079db602d83340cd03340cd19ae0458aae2aba62e2ae393f8ee038161d82e0188e2398a48a4691836038fe1785e0b85e05816578a6659be0a0280a02853836298a6798b4a7cf97be00582022c59d2aad5871e1c1830604d8b420c1020408b8b166c41dfafdf809782818b8b9d95abab81899b858585829b888ba082a18a0a0a0a11818b8b968021f8bafdf809782818b8b87ababab81899b858585829b888ba0a18a0a0a0a1181828b968021cf92e040960d002098262b8ae23b16c5b16e187e09b866582a738e62ba4605a620d8367383665996658d635a6e39a9f15c97d7c0812c1a0041304c5711d8b62d8b70c3f04dc332c1539c7315d2302c0506c1b4dce706ccb32ccb1ac6b1cd4f92faf8102583400826098ae2b88ec5b16c5b861f826e19960a9ce398ae91816028360da6e7383665996658d6358e6a7e2e2e163f7e021e0a062eaeaeae061616160a2e222e8202060406822828282846060a2e87f7c0af0a0cb971f5ebd7269c58b1615b912f04a83040d6942850a230614b973bf7f0182c5e2f57abd5e2f0fb4e060327accd61fd7b8c0e0f4781008042d9585ec361b0cb62f179592febe0403400826098ae2b88ec5b16c58361587e098560a9ce398162ba46028469b8ca328ca329ce0d8d63581aa7e3f01409044010cc33094d5354d50543f0fc3f08c0f08c0901c0107c9305c352ec340d0340d0150f43d0294f87b1f80a04822008661984a6a9aa6a82a1181e11812038fe1f83e498020b86a5d8681a0681a0fe0a87a05293e0202040a002222149090900c160a1604044e2816640c207c22222222520c28280486e47c6273ca3f7c002162c3ab56ac0850a14d8d1274383522850a146c083162c11da5f8f80810051188c2e8341a0c5a2d028b42653149b49e651482c361b298140a1b1188cd6977dbf47e0140885b08e11c1796720e41c0b01f07611c7783714e29c038930922ac6586007e0901202404824c0a81502c11c239135a3e2fc1f0140802288310615d499e33c608c1188336e25c9993301249c4995304e5d4490430480901202424e06c0d82310620cd7ad3ebe00041216160e5656560e563e16562a1e0e0eae421e062e2e2e2e1e0e5656561e1616d687c3df000c101162ca9556ac2060e2c18b024c49f0e8420408109810e1058b4608e)))) (b 464 (b 400 (p77Rp32 9 368 32 0x90080401ad0782d3f010081f1e17e781c170b09a6ece6705ffc280a4fde4f27f48edc02 0x630bffe7c970204b0680104c1315c57434c562d8b06c6f0ac3f04c2b054e71cd9715c7302d3123ce706c6b1ad375319ba251c41556f8aefe03058bc5e173fabd5e0b038bc56013a89c3a160b0742c7f1797c6231188582c1d238585e97d6d79f5f0002090b0b17032b2b1f773b2f0b3b3b1d2f210b030b0b0f0f0b3b3b170b0b0b2342fd2a9c39189faf92f8a781400883d0128c88c88d08d08d082e837a3995e86584a8c895e8e080b9068149d987d87d82e87d87d87d87d85387db1e7ad1299bdc97f715637a719df73f7c080e0685c2e234b89db6db6d92cc617258952ebb54cac5c2e170b89e4f298ec765f1725e7cbdf000808b2e1d5ab562c58b0a3d1971684d8f0e1c58b2e779f2e2ef8004045970ead5ab162c5851e8cba1363c387162cb9d45a677ff223d6fc07201705680fc03601b11182bc57e2bf15f862c5a62d31698b4c2d277f08383ac036107083820c51a2a310f03fc1680b405a02d03161070838ee5ad96df65bd5fe553fe8b0bf7c08010701c621307904824116acc161f058541e97258cc7a380a84824120925c5a175fa5f4e2ef8004045870ead5ab0e1c1830605797362d09106142850abc38b5e77d3df000808b0e1d5ab561cb972e1c183060459b42441850a14287162d79dfeae5e0616060606563f5f5f5e169696960606ee2f0e1e24242424165f4e7087e5717dfc060b0180c062b0fabd5eaf0592c964b0180cee174383c241209048162f538e12d7c1f0201a0041304c5715c4762d8b62c1b1cc731cc2b0fc130ac1548c5702d31158230701c0701c06c6b1ad3753) (b 432 (p77Rp32 9 400 32 0x100a0462f100901987b64d8394d99b862cee733b994e67305a500a0582c2e221105c2e18 0x1728f87bf7e247f5a2bf64ac9446bebe4bcb1a9ec97f298d9bf5f1daef0edf03617c000020da02c058150560ac0087705602c178370560741581302a00c0183704e09c1384f04e00c2580b01609d68f00e3f0141111c470648341d071bc370dc250cc130ccd32cccb0cc3304010040130083306c370cc1711c8f0094be13bf80c162f1795d5eaf0c89c2613038bc8e774383018130984c440e0c824260c148bcbe0e4b69e96f63dfe0382e2f8be57abeaf94e278be438be09abe818168788a22844110442284425896228be2fa26112960fbf80c162f17abd5eaf0788c363f0786c0e3f1587cfe0703a3c542a150a8ae03018bc5e004bbe0010b161cdab563c39d3664e872a7d2810854da30810204222c59d7e020a2e2e187aaeae382e5e422e2e082a142680000e2288242424242a0e0e042e2e85f80828b8b8baa4242138b97908b8b822009a1aa1606868683838b8b8d217c002162c39b56ac7bb62ef0b1ba84c893224d891274e991e2458b4674faf8001048585888395958c8e9d8e978e8b8e90838484828282858591a17c002162c59f6edc98b4a5cc990a351974234f8b060c58b2e75f80828b8b8b9fb7b783138ba597999985a397a1831f8b83838b8b97a1bebe00041a1616163e6e6e26162e2e16160a462e423e16060616162e87860ab0f8245f8020000a1082410040100060e8240500e06824050140301a0a840010040280a0ea980e55bc3ed8d47779503dfdde540f7ebf1acd7e35991e3dd) (p77Rp32 9 432 32 0x58326ebf058402010b2cb00216720a82e010085c141c098282613a2b5c361b1905c295b 0x1697697a2fcbe118be000041281603856158560002c0b02c01822088220e80a0e8420b83a0001605852a511fc25f00083811a346872a142850a0c2890e203850a58ebc34f534f535ed39f0380006020482c1615158ac06030385c3e0b0b854122b1389c0601038240e090f82412071584c120b058252ad3fdf0213c1c25128544e6d6db6c9e634e98c1a254e9b44a5f5da5ca6a92f93c763b2f93d2fa53f3fbe00101162d3a74e040c7162cda3165c3912a9c891223c79f1224a9dfff59f1f9cd1c315e8a12ae67e6caa7be8c7637f463be8c77afa9f00c0503a8530a614c158f31e63cc3981f00600c238ff06615c7f8ab0220b5378730660cc0dadbdf000858b2ead5ab171d8972ac4bb9420c0a3062ce9f3e2c5a33be8b1abfd16357ddc58d5de1ddeaea49f5d19f1f08e01d4f8060281c41182f05e0bc798f31e607c238e31561ec2d8ab15e0440382d1261cc3983306606d6))) (b 496 (p77Rp32 9 464 32 0x7c942e0c0780402d70080421b4c639a48d8ac040240f080401d4e11d6a0f90a282c160b 0x37b0ef89ddfdf021dc1c0d1d8ec62776db6c264f2184c622113add0e47548ec763b318ec766b4bfd1dced4dcf3e7bf7c0020a2c59f26ad583062cb8b1614b971685383162c5a306773edb9f8fbe9780b800b4b82381688a88a9a58e10701c29c288492bb7c8a58c08358c087b01a90996192b8848848848848a688490987d91db17fa465fd5e03aae0b8be2f87eafabeaf86e4a84210aee078902f80e2f85e0181875a1e4a82008020080ba1785e1b8be7da9def80760858b0ead5ab3efd09b427869b1edd0830078f00003058b5c75fcddfc06cd058bc5e1f082355eaf0c135ba2f018bc2e012680cea07438605028178543097f2fdef80760838b161d5ab5604dbf162c29b0a750810a145810276bcbe0b8be00004128162f80e1585615866158562b81202822088223b83a048420480a0480a0480a05816a4d1afe4f3f8d668d668d7be5bf97d1f0085f0202508c230cc1117c8320c0912c250946b12c6f12c1116439194590245908c230c40953868d18a2c78f90c8f1f01020222313a0d068341a0c7e1f0f93c2029148a48e0a2c9941e0e078381e0f0783c1c2326a5f1e5ef80040458b1ead5ab0e0d5ab2e2c5af0644891560cea10a0c2850e2cb833b3e41e6f80c04c0644d89b12e82d05a0b0b623c0ba0b4162dc2d85b0be524449490be82c7a92911e0b41982d05a16c418a75a27bf8c2ef8084481c1b8761d84c6298a62826050761d85a0b02c2b8ae15876298ce09826008601aa9696d2da5) (b 528 (p77Rp32 9 496 32 0x7941eb56ccecf20f007cb45bb22c0c4a09048dbe5b5639786a57a380e0a00eb0783a3d1e 0x3f7c002022c5872aad58f1e3cf8306648992a6c1833a849911e0468b160ceb9fbe04b80040458b0e555ab064c98f0e0c5992264a932e750812e0c781062cb9d7e3e011180810051188c2e4141a0c06031b8dc6e2b1580c064d1a934822b2c83cca350387c7203119ec6695f8f80404080288c461720a0d0603018dc6e371b86c562b0180c9a35269045659219943e350387c72031188c4e97737e9f018140345314c37265334cc0b04c1f07c1f07c0f0ec3b02c0b2d47d2d4992ccd13b47d3bc0707c051c40b14c533ec5353fbf01050317170f2b57570b1f1d1d1d1d0e2b0b0b073323332b2b3b1a432e231305170b17170043f7c580040458b0e555ab0a3c70e1c5428506648992a54e884200889042c28b2c77ef8b000808b161caab561420e1464c850a0cc913254e88424400216145ac2877ef80040458b0ead5ab0a1070a326428506448911075094220010b0a2c5ac3be00409658f5d758a21c532c8a2868a2890ec2a2200458a597619f00204b2c7aebac510e64a65930514345145d7614510022c52cb14cbbf010517170f575757090a202f0e2f2f1709092727273b364322250003041b09171710420eefd3e031060a03a298a61ba6699a660985a44912449122202609952549524d1a2768e449832338123f826298a63029b421d3ebe00a0041216160e747474484c4c1a1a0c5858583a42724c49264c16162887e4e5f7e023e0a2e061eaeaeae0a4a4a4a4a244e4e4e2876864a0a2e4a2e343087e4e077e023e0a2e1eaeaeae0a4a4a4a4a244e4e4e765886304a0a2e4a2e2e3486c0f7d7c0008342c2c1cacacac046c6c6c6c341c8484846c0c747c842c6c6c046c2c2d0f7e020a2e261eaeaeae023a3a3a3a1c0e4e4e4e1e766086183a023a2e2e4c862ef80042c48756ad5801c3861b3634193264c39d42647001cac59dbfefc090741b1dc7713db76ddb72b0c0300c05b4270bc1702e992560f3bc0554cd70ec3b4acac0743b1dc7752be27ef810260e0a8ec76276db6db6091387c1e07459161e8102aa516090e8743a3b1dab49e96bcbfc3f5f0002010b0b772b2b2b7f3f3f77333b33331de30d013ffb3f232d1b3d3d1f113f0b0b0d427bfe03c178131562ac1dabf57eafc1181103a02c0fb1f08ac7c09b1f03048c668633f007c0e81d47eb54cd80e56e0745f8bf19ab7eec085065cb878f5eb97162d1a3461c88a0c043010cf0ba30214586085cb913a1f77c04038210ec3b0e02036cdb36c0f01c0746cd946c202b4422540901009010092ccdc2140400cd4024110ec3b1094fdf000808b16155ab560400066cd9971a7408000000236008d8002b000b1634efdf000808b161d5ab56cd9b336340800074080008d8023a000ac162c61d4ca77a59f0f5f000702090b0b072b2b2b05080b151d07151d190c1d210c19020c05050b0b2315427c3d7c001c08242c2c4828acacac14202c741c7428643074843064083014142c2c8c550) (p77Rp32 9 528 32 0xb6db4341aacd4e90d165c1e01066db75730e87581e4d16e86a4d07b62e1af2574bc9aeeb 0x8fcbeef8084781c128761d84e0e93e6d9b671a3e7183a4b8962592a54806258065d92e01916128de298761d8bea47e5f77c0423c0e0943b0ec2736cdb36c030ec3b47d1f47c3b25c4b12c952a4bb25c030fc251bc530ec3b17c4753553ed3d54fb4e3f2fbbe0201c128766584e009be6d9b60182646912468024b8962592a5488e1292e0184a128a61d8762fa9d170965f0eddf01003038250ecc709cdb36cdb00c0f47d1f47c9712c4b254a911cbb25c031bc530ec5f5345c2597ddf0100e0943b31c2736cdb36c0303d1f47d1f25c4b12c9514ca911cbb25c031bc3b0ec5f53e4801025963d75d63b6dbf7df7b678e996ec25ce78e9ae596599f0800812cb1ebaeb003befbdb34100511d86e740a022cb80833f7c002022c5872aad583060c183020c58b06bc1952634ea15e6c1875e2c59f0e77ef81000808b16555ab061c383061c18306bc195362cea1565c1a7062c59b0675f8480828b8b82abababb1b1b1918b0984849d81218faba0828282268b8ba20621cfdf0200101162c3ab56ac1835ebd79b1e0c19d42bcfab162d18b3bf7c080040458b0e057ab560d9af6604f8f060cea116bcfab162d19df0400812cb1c1bebac3cefcc17cf0c37612ef7eb2cb8cc9f04010e09333321ababab0517bfafbf07773b13136b09992db17705099d33339d427c10043824cccc86aeaeac14ececec5d4d0d4c1c4c4dac2664b5141424c4ccce750817f1dfbf0241d05c7713db76ddb70100425495254040102737cdf37c0c4ad53268c90241228c041dc775d14fdf1600101162c3ab56ac081020458b224489722742a122451810e445a93be5801025963d75d60820825977df7ae88b0a37c608eebb797499f2c00812cb1ebaeb14428a28514345145d39d22151174008b14bb0cc4d8d567dfc101438248c8c54952d2c7dfc74773c7c7c7c0c5c0c373c7c7c5de57c757c747c8d8d0f80040458b0e555ab2e9dfbb765cbbf36648992bec58b3a6d0b3223c8912e2c59dbf4f80c02828068761d81a06886519462791e6b8660c89e1a84e1b8761b8726b8a65e91e1387e1384e278761da9ef801025963ab5d6186ca2caad861bb0a2f826965c6599d7c00812cb0ebaeb14924b1450d14516c80a100b44308514b2d633f89818583979787d7d7d78e2d1191c1978b8b878223a3a3c1833bc3ad179e858b8e1797a1f0800812cb0ebaeb15420a0410407cb1450efbef7dd853a4e8c52cb0ccf80040458b0ead5ab3e7cf9f1e7ddbb7e44891b68d19d424c891222c5833be00409658f5d759c720082080f868a28be28aec29a270459658667ef80040458b0ead5ab1e3c79f060c891226c1833a849911e0468b160ce))))) (b 752 (b 656 (b 592 (p77Rp32 9 560 32 0x8406037870602c181a823a41e26078427010b54d27e0e7fb59aed315058401b0d8683618 0x12dfefe030082c2e251010482071d8141e1b028281a150d8ac2a0520814160b1da578a5377714a6e6f80b0ae17c0000209a02c0584f0e60ac1581b05e0bc0184708e11c0280b02e0841781b05e16c0d81705e0bc0580b076b4f0de1e39f68d4d6fbf0105170e5757571d1d1eef63815f1763723b1d252100005721007272171743df000858b56ad59327dd8e376c651d163050b165cb28172a528502c59df79715637a719becb2fd3df2f800041d0582c0e2b158ac562b188c4620b0d86c3a210783c3e210f83c1e010e82c16230da52fd31c3e2f80001042058160380e0380e0380e000000882208816000000e842078000001e0001e078000f8160584ea7fbe0b2f800041d0582c0e0b0582c160b08844220b0180c3a210780c1e010783c02010f82c469478f80c165f0008c04110582c0e2f178bc160b028140a0b0d86c3a210786c1e0d0783c1a0d0f82d2cd97cf8bbe00101162c3ab56ac58b224488b1e4c99d421c987123c38f1224b8b1677be5801025963d75d65968a28967a69bb08e98e49e39e492b96599f00204b2c7aebacb2d14512cf1d32dd5e11d31c93c73c924b2cb32f8011658f5d75965a28a259e3a65babc23a639278e79249659666eec67aecf7a9f19fa9ab1efdbd9e7bb7b3cf7f9bf2bfd5fe9fb1da57) (b 624 (p77Rp32 9 592 32 0xb235da6d369ca1a6d3bac960016ac03ab158ac07a6c241947426320a05dc2d8140584014 0x2df1a4051ac1a02c500e50741c4741d0741d0741eb75a4615a48341cd334c9520cd320da31a48323c694dc6b53af9600409658f5d75965a28a259e3a65aa3a639649e39e492b9665d5df0022cb06baeb2441114511c32c51402800405864c00802ccba5be0045963d75d65968a289678e996a8e98e59278e7924ae59974b7c008b2c7aebacb2d14512cf1d32d51d31cb24f1cf2495cb323bbf010517170f5757570b0b27272717251225122c280c02250c021a12250c1f1212171742ebe0045963d75d65968a289678e996baa3a639649e39e49259665f74008b2c7aebacb2d14512cf1d32d75474c72c93c73c924b2cc866fd3e1580c0482806856158322188621856158be078be138560584e1393a1184e11826058461982609886158f6a43df2b0609140d2b2b194343432b2b5f0f5f272b0b27279d232723130b23331313432b7b42e7c5df000808b161d5ab562c5af5ebc58f264cea10e4c3a71e1c789265c58b3bbe565bf97c7f47c0217c080942308c1720c8320c2f08c2323c6f1bc6f08c4b12c651fc2f1643317c2308c0b06d4ef96fe5f47c0217c080942308c1720c8320c2f08c2323c6f1bc6f08c4b12c5f1947f0bc591fc3308c2302c1b52fe5f47c0217c080942308c1720c8320c2f08c2323c6f1bc6f08c4b12c591947f0bc250cc5f08c2302c1b52fe5f08d1f0085f0202508c2305c8320c830bc2308c8f054150542312c4b164650942f0942517c2302c1b53bd16d7dd63e9f01800074140604010040104143181b104171042c0184510429054151040a0281f07c7a53ef8e58cf75f23525de3558fc7c04010404432193232592014c80cae99270ac2a3b4db7c8a150291c8e4700b463e973e71e4568f78c76e6479c7fd1dcf7ef80041458b2aad587566c5a11e3450f423d58f0e1d428502c4a13afdf000828b16555ab0e8c9ab2e5478706fd6a10e3d58f5a2c5a73b4ee8f8cdf7565d59e356719ba391) (p77Rp32 9 624 32 0x86c01aed78b4560f077cbe5a2d168b459ad1a1d35aef57cbc9aed76bb5c1706cdd8a00d6 0x47ff3b0b15bf01050f170f5757571d1d1717175b06011601163c1d011d1616170c43e08e8b277c002022c3ab56ac70e224489b0a143800c14006324400b0c185813beea600409658f5d759c7228a2d8a28e00c28033288011630c58267dd4c00812cb1ebaeb38e45145b1451c01850066510022c618b04cfc2bb5e042832e5c7d7af5c4891220423468d1a72650013022050110bc7a7020c4173be00101162c39556acc9932ec78f468e5835e0cac33a5d08d46351af1a445a3162cc9dfbe00101162c39556ac78f468c1af065479d06047871e1cfaf1eac88b0e6c58b3bf7c002022c58756ad5bb761c3af5ebcd9b3674f9d1e1cd8f0e0d78f222c38b1675cf89be00101162c3ab56acd9b5ebd79b1e4c99d2e543930e2d38f0e4c58b3ae74fdf000808b161d5ab566cd912244d8f264cba10e4c3891e1c489162c59dd7c00812cb1ebaeb6db45145b3c74cb5d51d31cb24f1c924b2ccfba0040965d75d63b65a28a259e3a65aea8e98e59278e49259667dd00204b2ebaeb1db2d14512cf1d32d75474c72c93c72492cb33ee801025963f75d6db68a28b678e996baa3a639649e3924965997c974008b2c7aebadb6d14516cf1d32d75474c72c93c724b2ccf92e801025963d75d6db68a28b678e996baa3a639649e39259665fe7c25164020202508c2305c8320c8314c53054150545312c4b17c590bc4b0bc0b0942f0942308d4bfcf8b201010128461182e41906418461182a0a82a11896258be2c85e2585e0584a1785e1284a11846a7c00812cb1ebaeb2cbbefbcb3c74cb7575474c72e73c73c94cb2cc913bbc39f000858b0ead5ab76ed1a3364489136647871e1dd911e4438b0e7777873e00101162c3ab56addbb468cd912244d991e1c7877644791221c5873be34ecf1e00101162caab561c187066cb8326648992a8418d163438b06bcef9ae9e0040965ab5d6386daeca2caaf8a58e58ed9a5d668e996199f7400812cb56bac70db5d945955f1c52c72c76cd2eb34d1d32cb33ee8e00409658f5d75d75c71a28a258278e78efa279e8a23b658e675f00204b2c7aebaebae38d14512c304f1cf1df44f3d14476cb2ccb4bbe620c4e281a06061ed6d6d60606aa0aaa4e06663232026e5a5b0a665a3e5656857e0f81911214c0502f0400541182304e3cc798f304608c4a83512a0bc118670660cc0484b06612c5f8190ce12c2781907614d6bf97c251642347c0217c080942308c1720c8320c2308c150541508c4b12c590bc4b0bc0b0942f0bc2517c2353e24e8bbe00101162c3ab56ac58b224488b1e1c98b2a1c98716247871e24b8b3bc174b7c008b2c7aebacb2d14512cf4d35474c72c93c73c92572cc))) (b 688 (p77Rp32 9 656 32 0xf0bc5e2c1386a0d068343a380b68b427ac763d5e24d978c1a0f78ce039e540a0526eb2d 0x62afce63c4f8e76facf789f1cedf59ed9bf2e9198cd55653af5de76946efc04145c5c5c3d5d5d5c089c9c9c94489448ed0c489430ac304848b05c5c68890bf010517170b0f57575702272727251225123b4312250c2b0c12122c17171a2242fc04145c5c5c3d5d5d5c9c9c9c94489448ed0c2c489430dc304848b05c5c68950bf010517170b0f5757572727270b251225123b430b12250c2b0c12122c17171a2542cbfbf3b010517170f5757571717272727177f3f2519031f251f47197f1f1f123f171742d2c85008e80040858b0ead5ab1830810206cf8a1e3d6021e0858b3a5d5df00204b2c734faeb25124d3c74cb2d51d31cb24f1db24b32f80aca381040291918bc1c1c19b9b9b9b8d959581819a9a9a8d8fb283818d83819a839c819193a176f2df00204b2c7aebacf3cf3c70c34514430c354b2d134b320ba5be0045963d75d679e79e3861a28a21861aea965a269665f040950ee570112b038110ec3b09cdb36cdb08822144511448b1685013c2213c22160551104f0cc220ed48e9f000808b161d5ab563982142848172e44891be74e81005c6002e8c880165c58b3a13a5be0045963d75d671c30c8a28b661881c00c60032488058c599e74f8bbe0010116ad5ab162c3830644891163c385060cd851e0c285162cef3e14e8bbe001011614fab561c1830a442851e2c593220c5831e14783161458b3ba5ef803a36f80041458756ad58d1a3539d020420012040093800e80002448b08763e2994fa3d3e033460a0622986e99a66998761d8760e9860a9de3b8b637860378604881004022378221807229810a53fc7c0e85f0000083880b2860740782b05601c0784b0962642e89903a47c0f81d01e12c0784b0060940783b04a0942580b016b53c37be74585be00105161d5ab563c78f060c10d1a34387040948f1e0858e1e741dfcbe000105c1635038ac562b078401e0f0186432190e8383a211207400071a03c020b058843e941dfcbe000105c1635038ac562b0783c32190c9741c15008001e0007884481d0001c680f0582c1c941dfcbe000105c1635038ac562b070381c0f0786432191f8540200078001e21120000e340782c160e4ac9df6f8b229a3e01010168460b906419060681a069962c82a0a80a0106401064358142c8040501419064118460aa91ffcec2d46fc04143c5c3d5d5d5c74747474385c5c5c7c90041c38041c787404741c1c5c410) (b 720 (p77Rp32 9 688 32 0xeacf1f60c8dd0e84d165dd609235c4ca1f086f34a3b2596060313ca34f300160b354481e 0xc706082cecbe09501d801001c03b01d81cc31e18f0c7808c046023011804413604d026839c0aa05502a802c18e0a903080440c200b0638184076d59dc737f0182c5e2f35a8d5eaf1c8e472390e28d468b2291596432190d461402814e405178483895c844cec5efc04145c5c250d0d0c6430304cacac5c4c8484240404e484045d0ba1b6df030501a532980e170b8584ca65303b345acd2794cb6593a924925b248447e3f2ea56cdfa7c060500d14c5300d0b42d0b04c5314c073342d3344f14c5b164751244916c490443f0fc5d529a7c5f0181414c530010d4350d0485314c0135c3f35c4b14c710e038038131344d19c71134401014ebe0040965975d75965a6492bd28d259678e39a5820aa78259667dd5c00812cb2ebaeb2cb4c925745144b3c71c12c10553c12ccfe778bf7f80e0b8be2f8aeafabeaf8be2f92e258965793e4f93e2f8fe380c0058165700401004058fe058162f804a500a38762f7e020a2e2e30aeaeae3a3a506242420a4e3a38383004045438042e8727717dfc060b178bc62af05abd5e2f1794450282b90c8643178e4723102814aa39028bd2f7577c00812cb2cbaebad32492d14513c12c10553c12cca2f2b808ee3dbf80c162f178355eaf578b42c163d93c9e4f1795c8c1a0d10010570d0085e104a73a7c780040458b233d5ab0e0c78b46d48b522bd3850e2c38b36153870a1458b0674e7cb8f000808b16467ab561c18f168dd9776457a70a1c587166d3870a2c58b0676e08ef8011658f5d75e79a69df7dedee9825a65a6fa7b964ce996399182f8e0045963d75d65977df7b71ba0824824beec60ba49258e6710bbf010517170f5757575f5f252563636337713b060225254028711818124e25171743885df9d80828b8b87abababafaf92929393939bb883010c128c12a009388c0909128b8ba1faf8eefaf800106859d83959595a1a18585909090899f808785878591829f878282858585a176d473a2c62b9fbbe020020181c19852148161685a1682a398fe258fe0c8822f85e178a2108823f8be0a82609a99fbbe020020181c19852148161685a1682a398fe258fe0c8522f85e178a21c8523f8be0a82e09826a67eef808008060706614852148161685a1682a208e63f8963f8322f85e178a2318fe2f82a09826a4a00babe1af43e0340160a01aa20e20e08e10620e20e56e2e22e22e20fe0fe2c21061064de1e219610632e14a0d60fec6f4e33bd38cfd73e01582022c58756ad58f162c585168cb8b121c39b2e1c58b3b478dc1f4f157e731) (p77Rp32 10 720 32 0x9826484d635d074381a3c81a58d63589633e50604d213d12603d0a05c17829905fd0148cec3e8be 0x1baef6f82feebbdbe0bfe7c5c101438248c8c3ccccccc6c6c8c8d3df51c2d1c748c1c6c6dcc341c6c3434a45d7d0f7e72c00812cb1ebaeb1c72cb3efbef2cf4d38673c77535cb2cb33e5801025963d75d638e5967df7de59e3a65bb0ce78e4a6b9659667ef80040458b0ead5ab081420406bd7af0e0ca8a147462148740023c1058b2c00efdf2e00101162c39556ac20508101992264a87065450a00750800c7400200105963b33e557fdf1600101162c3871aad58706648992a3c393167508b123c389125c58b3b553ed3cb8ef2f876ef8086581c12876138c6099b66d8061e9121e8c64b8962592a5488e1292e0196e1284a298762fa91f97ccb0eddf0100e0943b09cdb36cdb00c0300c0f224892240325c4b12c952a4470949700c25094530ec5f52551f97c3b77c04038250eccb09c0137cdb36c03234892340125c4b12c4900c4b00c5f0949700c25094530ed48f92b2f876ef8080704a1d996138026f9b66d80646912468024b8962589201896018be1292e0184a128a61da9fbe00101162d5ab560d9b3662ca8a1474100080c2033681315083c414162cedf000502030d0d0d0701170b050501020211020b0b050505020207020505050543f7dccc7c04081188d068341836ce9559a552a5911898ca1c0e0b506d96cd18386c3608c46444af87000c10b16155ab5607bb162ed89d2e3008000051ec7e6401f582c58c3a3e0901020462341a0d068341836ce954aacd2a5911898401c0e15489466c870d86c1188d2fad337e020a2e2e0aaeaeae07dec6c6eec676462c04000e890303b25a0680ae2e2e2c873e315be4e279fb0f80e80320b000c890448209f12889444a2031018994c79a19101b8f3423a01b1c085700c60310188fa40622a9018990c2b831d03401a02b803107783bc254d53f8f85f0000083880b01601c0f86b0560ac698d309612c1f83f03e16c0e81d01e12c0784b00601c0782508612c0f80b016b7516d3fefc090cc1d04c0f03cb32ccb306c37044111fc171fc3303c75000460c0110c011328081d430020080444310d4dcf9dbe00101162d5ab561e1b3264c891222db83024c99f12dc58b122498b1675f9f00008120b0581c562b158ec763b0d8bc001d000184606110745e07038740c060582d28ce9f0f7c002022c58756ad58b1644891368c081120449f4604489161ce8cf8b0f7c002022c3ab56ac58b5ebd79b4674081120449f3a8c09d12245873bc174b7c008b2cbaebacb2d324945144b3cd2c10553c12cc)))) (b 848 (b 784 (p77Rp32 10 752 32 0x2ace40e8370dc1a068f20881f089630ec120221308958730d8360d82e925330c63acea0a0c45901b 0x3e5014410b5ad30c63297712c4ab124a8298a5416257ef850014101023468d0c0c1830a14d8b16145820a242820a1810522763a2fbda6dafeff7d76794594d5fefaecf28b29abff2bc667caf199fef810004101060c083060c41c56204071e1d58c184c5911e34989100c19d892cf1fcd32f65f1d6f8f8ce64b2f824028701289a2692e46a368d846139da1184655862448622e9da92846118fa9a89692896118a6299caa5db653dd8f97a37c74af4fadf86e000220f14012819b16a21e8cdc189ef13de27bc6e0988f168a2d146e08dc1566e008c2879c670a1e42ec0041dd23826623ccb68acd17563704035806b8bc6f62b4e2da7e38f8780c016250626385215806018f2560f23ca46318be318c27880844962631e2190983c81605bb0562938327f10b021412603b0dd849c22611324f94846623df1ef90b483042d216983c49e26f127803d38268710b2704028216216853c218c1c20c35bbe4801025963decd75a63a69861de1abbba1c29ee5ce9965be399bbe00409658f7b35d698e9a6187786aeee870a7b964ce9965be3991beb8010259638bbd758a19e18bddfd8a7c6ec21bb192e8a596c991be58010259638bbd75ab386ea2e8b3c6e8b0ab1aa58265f1f5f0b0002010b0b0757412b2b610d0d0d8303032f0315835f3b3b5f21175f611d3b0b4237dd2c00812cb1c5debad59c3eefec59e316155d8d575d2c13237cb00204b2c7177aeb5670fbbfb1678dd16155d8d574b04cb9fbe00101162c3bb56ac18f162c7af5ebcd973a841a32e0c297162c99de7ef80040458b0ead5ab0e2c58f5ebd78b1e741a10e9c787124c58b3e748cf4992c8fbe00409658fdd758edb6fdf7ded9ee870ce78e4a6596f8e65be0d0162807283a0e23a0e83a0e4190683a0ebfd6eb48c2b4906839a66980a9ba1a34906348d2358d6d189ea7563675) (b 816 (p77Rp32 9 784 32 0x84c2e6d128ac363b157d526929355b71f928975b6db12c5bb1c715a0526495a96c21bb8d 0x142a7c5d7c000808242c2c1c808080182430302c48484874842430083018182c890d85cf8c802f8001048585838f8f8f8305058587830888888e908581858305948521349e1b5f86cbe0013808160b0581c562b158b4e6180c45c5a1f0f87c3a210c114302d058a4e6940426800dcf85af8013010485858396161603030c07830f0f0f0e908c0c03059487a11c6e7c2d7c008c08242c2c1cacacac18005c5c18747474007484005c1c7c5c182ca509a373ebe004c041216160e5858580c0230300c7878783a42026c10466c0c1616528478f9f5f002302090b0b072b2b2b05011515231d1d1d03011d211703071f1705290b0b423c5cf80af8011810485858395959583000b8b910e8e8e8e90800b838f8b8314858521a16373e32be00041216160e3e3e3e1216162222223a421216124e16160a5285ff7cbe002f8083a0b05914be2b1587c2607018ec6e59189648a1d1084c3a0b2d8743a1f0d82c16234a1c6e37ef97c0043010741627158ac56030981c0603188c462370e8840237078fc02010182c162309a50001d7494f610410910410a7499c0004109338a00c59618eb162c514422020b1baba659e78a0826482189ddbb269c21313a34682702040769d3cd764e7b972244892674e6204187676264e4426128080802681708076764f8a76269f63621212122684af178361e570802c161141a0d06151389c4446110445e7116054782f0a95c0c2e0e8743a9438dfbe5f0010c041d0589c0e2b158ac1e1f0f8c462310180c3a211083c7e010e82c162309a507025df14e9f018830501d14c530dd334cd3304c2d04c135ed7b5ed13224d10cced59513064675441314d2f16d483bbe298a74f80c418280e8a61ba6699a660985a4491244826099525495268866769260c8ce048fe098a6978b6a5df8b80828b8b87ababab84851007179784849393939d882192128001820d848bac211fd7c051ac08068111ac6b11d8b62d8b02c0b3dcf73dc7b20c8302c0b284a1284cb29d0d4c4d72854f05c5f2b40b50c6b5272e345df004c10b0ead5ab066cd9b264c9a72604ea1324d3831e4d08b3bc98bbe0010b021d5ab5608d9b3634993269491d4264925042c9231675f230208052323178383830b4b4b4b250b23233535355335596547356b0b17355f23427c760407024763b13b6db6db25aadee5b2d92c966f2c964b3bb19a5486a93b964ce5f12834963b4a7fbe3b02038123b1d89db6db6d92d56f72d96c964b37964b259dd8cd2a43549dcb2672f8941a4b1da5fdf8b8082818b8b87ababab859b0b0b2c858583919191b3831d88a197918695028b858ba17e3e23010200a231185d0683418445e2d168b42c410884416351a8d5362c2c9948e352c8741023088a44695f0823020805232317838383112f2d2d2d164111110b8f8f8f9b2c5965478f591d7d11292343f0a042832e5c7d7af5c59f3a74e9d1cac58b0f7efdf56ecd435d7c9d3165cb803beb801025963d75d6288714cb2c9828a1a28a28bb0a200458a58a89984cfe6fc07820c06402c20c1340cc09c30c30c30c25825882c4ac0ec4ac2cc1840f40f40e040c35007818425807820c8318) (p77Rp32 9 816 32 0xd2bca833c074d6600f15c743c2e15d4aed0d166041d62104481f46a348a54dd6bc024940 0xa70ef57c15a9f00c0502a85306e57caf95f07e13c2784f09e09c308610c21dc238230463442b8ed1161842383f01e0441e8530a6b5c59f077c002022c3a74e9c18d1a346860e3468d1674921143418d162c41dd01c152867f0085f0005f0082702c0b01c2b0ac2b098100340d0183b0ec3b074210982602c140014d038363e232f80006020882c16072793c9e080c0281a0d030944a250e8845a08118183e0b0583d2ce179238a4be478f8081005119cce6730398442610f8e4020101010482418000722400000361b00a54e438ca6fd3e03028068a65380287a1e87822708a27088e43816078a2288e2438a20188220a945b7dbf2fbf18ac72f9f5f002302090b0b072b2b2b060006061d1d1d2f06061d21072f071f06070b0b1b437fe76f9f7e8f6c7b54ecb9f2cb69ed3a0c8e033ba7e3e022982012230ba0d06830e82c3a4522915060703964ca1301a0c224701874462344a5de4a80029c3e8f8043b810108461182e4190641828028282e8ba2e92a008022c8ca018004a834358000a04611900a57330717df5f002b020d0b0f072b2b2b050305212121331d2103330927050b0b2943ec48def8c56267c169bf02c20ecf80e19e0b00d86b0d602c41883106080018180300802291d08a1ac748ef006454120931ce080c42dac0ff8022c0a70fa3e010fe04042118460b906419060a00e260980a16e5b96e329460e0e62c94a0a0461190003a9374e306b7be36be0016041a16160e5656560c0016160c0a0a0a183a4200160e3e160c16165285ba1c85cd73f5f8040a130b85c1e3f1f8fc34220b8c432190607c34231188c76431785c0e170d05c2e7a4b21735cfd7e010284c2e17078fc7e3f0d0882e310c864181f0d08c46231d90c2e070b8682e173d0bd2b2dbf3721010517170357575703021309090d2727272d3b43042d00030404031706440242cb6fcdc8404145c5c0cad5d5c0c084c242434bc9cbcacb4ed0c10b4000c10100c5c1910090fb69801025961ab5d600241058a2863328b2abb096004280583002675f7cf00204b2c1bebac30cb2c70c30c75515418433412432c38ccfdf364c002022c58356ad580022040b0a14186224489d4204580041400b0280e8e05079dc631f010204617399cce61a0f0a0500f0d0ac562b2c994500314068460a3e8792a72380d3f1f0114c10091185d0683418741641209148a450381cb265098f42247228743a23119ad2))) (b 912 (b 880 (p77Rp32 9 848 32 0x65bbe2da272b960cc555315760b0582df0dd6b355d14e72820160a0f879aceb034b5bce4 0x1f2cb00204b1ebaeb04104b2efbef5d17451c1069be306f2d3333f7c002022c58756ad591224458b0ebd7af0e14e83060d2af06bc58b2277eed7810a0cb971f5ebd73a74e9d1c00023468c18a146218100640804604297005cb1dbb7e2cc4780502211c2382f20e41c838590b20741d83b0040084989312602c0600c0760140102a00a0084787f00a0943780208eb5f7450022cb16baeb34d34100045144310400000002040008a00b20832fba28011658b5d759a69a0800228a2188200000001020004500590419209cf87400020582c0e2b158ac1a0d068743a1d0180400000f85c02170582c1a97c00420471c5483861aeb85044c5431c002189902588924c33fe01882318ef7b94a5dcf63785a718f2d78da7394afba00409658e2ef5d68a60a65ba8ba28a3820d28828965a665f74008b2cb1ebaeb4530532d1451147041a510512cb4ccbc348690d7e76020a2e2e1eaeaeae4a4a4a26264e4e4e26161e0404a64a0a4a2e2e4a8742df000858b0ead5ab2448909124c993121438204a4902242c5923ba2c5df00085910ead5ab1e3c99326549050e0812924941121648eb177c00216443ab56ac78f62c5895247428704094b04a0980b24767c58bbe00101161d5ab562c5875ebd79b2274283060d2af460d78b22771d3e0b97e0080a1482e2c81e2b8ae2b8a619866538721c872548201d816218340d098108342602e08291ff0a2ef80041c58756ad58f3ea54a95a38e850e18319587432c1638eada53b0d7eb6331ef796b7fe4cedf003c10b021d5ab56089932694905423c925042c90b16a4eb973e0ef80160808b0ead5ab06448915ebd7830a7508d5e0c3af162d29d4e33b87c063bef8101c011d89db6db6d84c0e633198c02c731a4c46a92798d8e132798c76d74a3fe3c28bbe00107161d5ab56181a952a568e3a15087587432c1664eb899e2ef80041058756ad5831c387031c3870904741211c0c70b3e28e) (p77Rp32 9 880 32 0x80402e9843e5d2cba8332f5232d2e8160e19f36ef7778ea41c0ea7039d78a95b917e03 0x2973f7c002022c3ab56ac0110858b0322448850a750972214011162d49df9fbe00101162c3a1dead5970e5cb83e6bf9a17e0c1a1163df8f3a3d597162d19dfbe1c002022c5875e655ab261cd9b264c1835e0caa15e2ce93864c5873e1cef801025963ab5d6bb07610c30a0bae187786abaec3780ec14ae59719667c00812cb1d706bacf3cf3c70c3bc35430d784bbdd7eb2cb2cca7ccb050010f829324c929d71b8ee30710c4310c1cc53c5c535845715e59c681c7860db081332e973454c5df00085890ead5ab003870e064c9930e7508e003808b523ceefd7fefe04c1d8571de95cdbb6f6de04c9586331e63cc78c709e05c05a6305e80d538fe0941282504a0263bc778cb5abb3c7c42a72f80004110581c1e5f2f97cbe2f178a452292190c3a4f108841e210582c46963aa2cb7647f6e46bbcbbb31ff7c005041c0861a343834e1c287000c2890e1428d0e75edde86cd9bf2cb18bad27f1f06507705f00003b0020f100b28700702b02b02b0cb0db03f03f03f03f01f0cb0cb03f0dd0dd0dd01d02106500f0650cb00b00b0230fb620f7f81e0b97e0080a1782e3581e2b8ae2b83e1083a0e83a0e81c0f83e0380e0380e1d886068021683e1802e0b024a41eff03cbf004050bc171ac0f15c5715c1f0841d0741d0740e07c1f01c0701c070ec3010c0d0042d07c1705c160494b177c005042c58756ad5822448d883634489264c9893a84c92042c9231674bfe3f0af02500b07104b09b09b12f2372372370011251251251250921571d31131d305f0af0fb12826b1250011250a70a71ce09463f8bfe2e7fff77c17010010383f0c43103c411044123c3d0f51f1cc1f02c1f0545103c030f4290a40f0a40f05d4fa86e2ef9d177c0020a2c3815ead59b2234881563c2830a14e8f3e1478b1e7689be29d3e03028068a60782aafa669984e09826159523e9520a93e2f81a0180e0180e7d8d25f806048aa03816298a62fa9f0b0b0002010b072b2b2b6f3b3b2323df1b33331d172127230b27230b0b0b0b271123230b43e2c5df000808b0ead5ab062c5873644e85060c1a5162c58b460c5853be5801025963d75d619658eda2e8a1861ca59659718658a67)) (b 944 (p77Rp32 5 912 32 0x5ac210842a529294a8210a52109f6c6492950521 0xf850081e1785e140a050280840a0442f800011005005d80340a0582204) (p77Rp32 7 944 32 0x2450a142850a14240408a12de9ca8e5ca090e98081021c0942804081 0x78011ff015ff015ff015ff015ff015ff015ff015e00412140bbae7ba00020024dc19c01dcec511cd4c08df0981fb6d22cb6481b7c2607edb4996c9034de8c29ba028142df7cd74510427e002780020)))))) (b 1392 (b 1168 (b 1072 (b 1008 (p77Rp32 5 976 32 0xe7210a4294a42939c2a4a4294b029ad6b5aeb55 0x1ff000aff800510240a050240a142609028120502f0240bef015f780afbc057de02bef015f780057de0015f780a) (b 1040 (p77Rp32 8 1008 32 0xd08080c302f32322014f7a4b1da739f958fb477775c081d1c162b1a080c1901 0x842616278272d961864b237df7c0008246dbef92002081befbe48008206ff000504c050482828081e787038600800080808087060700028181860280838700000000a1323fe60610410228208000038600e19e000080299cddf0614683080c1850a1408002080800604003020cef37bf070b1b0709010101010007070b0b0b000a0501070301070042fe00942100000084210800008005424ffc40c71441040830c30c114208000010008cbfe19618a28a28418208e18618820208808465c2fc32c30c10470030c32c000108108108cbff872e040800a101870e1cb80001400504001020a00ebfe1961041861960001001020821197fc32c20830c32c000200204104232fc30820c30c000004104232be818080980a080980a0249279223246c03041313c13fe0014) (p77Rp32 7 1040 32 0x182c58a18047142850a143454a95346860a023040119159a62c2060a 0x280b01602c0b0118027fc057fc057fc057fc057fc057de0015f780afbc057de02bef000afbc002b01202602613c13e99392f88b9989111d82cf0192091b6013d9006fc301313c13c4))) (b 1104 (p77Rp32 9 1072 32 0xbf104c22b0b828a0110483404010b024220906828140705024341706824140a050a4320b 0xec5f17c000080502c0b2bc990ac2b12cb716caf14c031ddf32fdf32641d2cc212bcaf82c5712c5715caf02c0b08c4b536ffec1047001040d5444148adcdd4c808d0c8008a87e80600094f431382ddccec6dc2c0c444e04887a260bb85f41444c143d1305382e0b0485c160bd45504e8aa09f42c1705c1705b2437400c69ba022442) (b 1136 (p77Rp32 8 1104 32 0xd0a010a010b1b0a0a011509904b2421220e0a091c1c0a0a09031a1f1f1c1c0a 0x1ec2f09e12015b2367df0bc24f431305f860861820801860820841800000000001194995717435915371123545554912ee2aa209bfee87a27d85c160b5154513515451382e0b05fc00008f8000015f000002b5454513545451382) (p77Rp32 7 1136 32 0x4a7c70e949912202284c04482d0134040b5449c4081c40809162d3c7 0x2feb410389c0500013004c013c004c000404004c048f000000023c0000008f00000021e170b3310303311138123f4ddc044fd31dc44fc30c30c200008300300033fe83e21d4492182083c6c4504301386000086362626009800980098280500be000000047cb64229a482010006)))) (b 1264 (b 1200 (p77Rp32 7 1168 32 0x48a512244884ad5b314284c9901e3c790203e3c697205c960c4c1025 0xf8400084af800000005780000011e0000004780000011e000000470aeb8aa02088975c5501044490090080c0049250a06df3c5d59c4df3c5d59c4f7cc5d5913df3175644ffc00504ff001413fc00504ff001413fc050413fc054012ffae88240c4e02754004a042806a09e0027c2108420000010842000c0563f8421084210000008003015d96000480c0de80286091fd6821c4) (b 1232 (p77Rp32 7 1200 32 0x18606123a54a913424a983832001244881d3c30c912244d151ccc0a9 0x802c1110480295212aa5d58952a84a954254a1355f244a176c01b86c01b500101280a1da5dec1249a4919a62269889e0094300404c3d54413c0aa9f989334498e24d413c00008ed8036009f08001084012bf08000084a) (p77Rp32 7 1232 32 0x9b002214e94c993eb84176ad920f1c7078f483878f2a4c911468d19c 0x389f89800000800081918f88000008000091754d41004a8a06028094500c0504aa01225502112ae0010248018049068d89440213249008e03208dfb2462380cb037a460a2426202c40a6b3521b0016002fda800686c00b0016002a954254a8485613868550c141212a1828242543050484d530044))) (b 1328 (b 1296 (p77Rp32 8 1264 32 0x2222181c3d3d30300a0a0c0a09242418100f0f09240303127a11303e2c261bc6 0xd0003501340003504c05444d415404e66666600645644733333300232b22333000232b22303002323b22304c1301304817a186aa427a182ba427a4b2260016002c08502f8400084afff004ff0c10430410c10070420411c404332060949248618050de04aaaa4ee600e464924347a034930cdb50d755fae68ee3e1d0e8441c0d068340c11088443a1d01014100e010092) (p77Rp32 9 1296 32 0x1008031491041b8e505bd1ecf6773b804e6713b9cce647ae8a0500e89c3401060284422 0x1fbc000808082c2c346c6c1c6c5c3c6c34142c5d841c1c2e0d1c2c2c1c14442c5c2c2d0b95c5e0001008040b57a64562b2f8bc5f333bb7c462f75a643a530092c96ab1192c160b4adc86f000202020b0b271f2f17271b332705271703612f27832b1f0b0b43f97801f81010105858f93878f8981958f818f8cb08fc1958b8b8585a1f86f000202020b0b070f1f130313031f196107071f832b1f1f070f2f1f0b0b43bc000808382c2c1c2c2c342c2c00780d841c1e0cac2c2c1c14442c242c2d0ef0002020e0b0b07030b0b0d0b0b002107072b0b0b071e24300b090b0b4543bc000808382c2c1c0c2c342c2c00841c1cac2c2c1c7890c02c242c2d150ef0002020e0b0b07030b0d0b0b002107072b0b0b071e24300b090b0b4543ef0002020e0b0b070b010b0b000345232b0b0b07071e24300b090b0b42fbc000808382c2c1c2c042c2c000c84ac2c2c1c1c7890c02c242d150ef0002020e0b0b070b0b0d0b0b000309212b0b0b07071e24300b0b0b4543bc000808382c2c1c2c342c2c000c2484ac2c2c1c1c7890c02c2c2d150ef0002020e0b0b070b0d0b0b000309212b0b0b07071e24300b0b0b4542f7801041163c6596fdf0d638f4d34965de65d780040810b0ebc58b17fd7a156bd7870e44891162d79dfe186080082084104099fe1860800820841040994d01004ec8251250da00242301304d000350134000d404)) (b 1360 (p77Rp32 9 1328 32 0x6ec98020100b2574de0400402db683358ea659328021c1588c3c1e0b0584808050280402 0x13cbc000808082c2c1c7c5c4c4c0c7c643c867c7cad3c5c5c2c2e4d0878bc000201008160b83c1cee2fc392cf793838750e77198872e2b3b81c0e0f0382c16834bde00102042c58f2e3c783363c787427c7ab0e1ce9d3a2c5c73af0020822cb7ff1df5d34c37cf8477c77eb5d96592cb7ccbc002040858b3efc39f2e4c983be3d0873e1cf9f565cc99322c59f3b8febc002040858b468c78f063d08b0e2c3b7562ceaf461cdaf162e79d780040810b161c7830200589423c78b564c98f3ca09bc162e29dd780040810b163c783063c3a1162cbab264c59d4e4dd8b171ceb0ebc002040858b1e3c7831e84bab264c58b3a9c987762e39d778010411659e3be79e1867c358e3bb08e3d25ee65af0008102162c3971e3c1831e847ab0e74e873a2e39d65e000404041616871f0e96f6f63b0eee66430e56fe7617f686758cbffc91cdb699afe39d6971cffa66473fe9991c596d7165b59e39a7a3de9ea7a9f) (p77Rp32 9 1360 32 0x80402fa058061ad0860061c017637a640181006830100804020196471ba0107c4802d8 0xf65e0004040416160f0e96f6f63b0eee428686870e5686860e0e86a70e16e68631d975e00582040858b161c393266c7811e1c003423c98f273d58f3c50a1326745b13a716bc002040858b161c783360c080432d3ab4e0cf1e3c245c53a70bb72f005b0202020b0b0b07071b0f010f07000321272b2703031e1e091e0b4543c9f3f178013e0201008160b0384c26130187c1e210f8ac9e170b86432190582cbe97b0f09ef2f000177020202070515190d010315110f1919213b0f0f097343f5e00102042c5871e4c1930e7c38742bcfab7e3ce99321c58b9e1ceb5f0b5f0002050b0b07070f3f3f0f77033b03071d213f3f3fff2b3f3f430f3333773f4f6b0b4365e000404041616160e0e0636ee1e761e0e3a26f64226964e564e066626172e863e020782022030181c3e271389c4e0f0184c0e3f028941e6f078cc1e0f0787c261f0784c267b13a5780040810b161c79f1e0c9873e9d389427d79fbeacf9f3e3c9bf4e7c58bc69cefbc000808082c2c1c3e5decbe2c1c765d0d0cd5dc84950cbc94ac9494943c85b50c942c2e450bc000808082c2c1c3e2decee2c1c765d0d0cd5dc84950cbc94ac3c850c9494842c2e4509af0008102162c38f1e8c3a30e0d7a15ebd5a74e3ccad4f5458b9e77ab2fb8f82c5e0001008040b0592c864b3fa5cee9717a2c0e1d198858f1f15c7cfe0b41a59ebc002040858b0e5d797268c3835e3d0af3eae7973264c8b177ce))))) (b 1584 (b 1488 (b 1424 (p77Rp32 9 1392 32 0x9b87258f497008020f00c301e0a0783c1e0e00bac2017010080201060321310824b5f504 0x1b3bc040000e0380e0d836386522388e615d9294ec149fa1cd09426100a08e0a109424290a49f525e489463bf80c162f1795d5eaf29e3d8edb4bd7d8e096f8144e81009008040449008025129005e2f4a55f00020b0b152b2b1d7731312f57311d3781530d0d750d0d0d0d2f0b0b42fc02050b85c56572b8eddf6731bbe9fb3318eee66233170b8aa4086c364040970b8c20b85d2f47877800101010585999983c3c39dbd8ec3bb90879987999b95ad87899399b78585e3a14787e1a3c3fd87fb0f743b85cbaf80258105929692928098928312828d9092958e8e88080805b5a1b0af47adeff9e19e1be00105162c387224489152a4f8f064c3b33e847a91ea79ab1e3cea9522c5af2275fbe00105162c387224489152a4f8f064c3b33e847a91ea79ab1e3cea9522c5af2275e000404041616cececece0ef6f6f6be3a3e421e1ede563e3e1e66661617168e86b292f000202020b0b43434343077b7b3b7b1d77210f25430f25872b2525250f216d250b9142f0008102162d3a74e9c383060ef89423cf8f3e3d59f3e7c7937e7c58bc69cebc000808082c2c1e1d2dedec761ddc3c841d0c1d0e1cad0d0d0c1e1d0c2c2edd0) (b 1456 (p77Rp32 9 1424 32 0x70302c0abcddc1c01058cc2c060d03f0201c78ec1e0fc102ab2f30986e3001050281f14 0xd687957727799476c1b9df0120040e81d03a1b4fd51323a47585c211ba1b5080a57ea39e10a1342684c2891d0a284d09c270a614c9fadb9df0120040e81d03a1b4369faa264748eb0b5aa37436a1014afd473c2142684d0985123a14509c2742614c2993f5be71e57be3ca66c67a33b93bcf78a8119d1abb725e01001203403412408608609a1361360360ee04618e1060ae04604e07e07e14620e04a07607607607e07e086086c68719e03c0160b80b811826e26e1b636e36e2fe05e36e3a60fe30e10609a1963aa0420422866d60f20420780f2304136136c7bb57c317d96f7fbcabdbe61f2fc6ff47c08801422437c1a032c1bc05c3cc48c48c514fcc0842dc16c0bc06c5740840842dc5140842542549a45158d56de1fdfe0382e2f8beafabeaf8ae2f8be138be09a0627a1e1403e1104411096142de2b896258162f8be8fa93990b7c001041c3a14284087120c0810e4cc84122c204082421902244a73bd19cd853493bf78600cbf008200a1e02814542a150180411040142e1f0108804170c018040e070bd2fcb8ad365bc000808082c2d473cacac1dde8ced4476bc0c856d6ebd6d6d6c3cac3edd6c2c2c9d0) (p77Rp32 9 1456 32 0xc0889f6d46fb77138a01832571e770580804100829a0f75bd80201a8004301807d836623 0x2fe3fefe0785e0997e5fd7f5fd7e87afe5f86e5f97e21afe57b86cda460784e0784fa192449124492be0784e1397e0e2989b1ffb2df2fdc03b042c58756ad5871ec41c1621c0cd36247971e5c897363cd972e2cef7c002162e0c182ccdb31e5cd9d425459b166e58b826cd8b1634ebe0010b161d5ab56849916a4c3c13a847921eec9091e4890c162cb1d7be0010b161d5ab56849916a4c3c1007508f243c909763c9121658ea63793f7f80e2782e2f8be17abeafabe278be438be178262f85681a1e0d83a0d83a05014050142b8360e83a2f86a7a840a45dfe0382e2f8be1fabeafabe279be2f90e6f8be1f8269f85681a1e29872298729781405014050ae298721c8be0c9b21029f7aef078f80906081188d0683418dc36630384c361f1b984f27f3288c26230988c26131188c1294fbbaf801d8104858583959595bb9d97859d9d8e878d8c8781878183879d9d81818585a17ebe000a041602021e1e1e0e0e0e0e060e0a12021226120202020a0a1e87eb01333fe3cadeba7fcadebb41b77c040000e0d88e2388e615faa9e101ba702b00a14aa71cc28424284248e58c28425090a42927d4b6c3f0f7c002022c5ab56ac5973e2c5892e7d3a73a2c38b0eac18b0e1c58b3b7c2c3d7c0008342c2c1c6cacac3c2c5c6c3c143c8c5c841c1c6c1c2c2c5d0e1f07ddf0100e0843b0ec073acdb36c0f0ecbf0ac0f1040f2ccd741ca90fc0b0fc0b3ac3f02c0b0ec3b5336cd2736cd275bd7711f5fd7c0800c1a0d45715c5715c5705cbf1ac570ac09164131bc1315c3703c5703c0b02c1304c0b08ccf530665e0200020640640641828e16664a24a20df21a45a18290c2ef1c2ca63aa1ba9661ba96721a9669669661ba4a32ce96614e14f11ec5bf525903))) (b 1520 (p77Rp32 9 1488 32 0x9a4d26522c802f258f0e052d0d07e4f321840803f20160b81016018a80403320102c1706 0x5e0004040416160e3a5656cfaecf1f963a33360206021ea2021ea356460202021e76a2a6161685e0004040416162a56560ecf8ecf1f762a33360206021ea2021ea336460202021e56a2a61616859780010101058388919187b3e1c799e18c8cd58180a897a8cd9180808080808795a8a98585a165e00040404160e2246461eefa73e77a6323b7602b25eb35646020202021e56b2b21616865e0200020640640641821820de2504a24a21ba4a2ca76a30965df6a23042ef3820ca96652e96721a4761ba96696614e14ec631a2f00800301a01a0a205705704302b0570570bf02f01302f01700900b03107f02b02102b0210870870d902b021021023023626fb5e03800e0ac0ac1b426626615e13252652610625e10608212e3ca11ea2a0d60c60d60c60aee7e0d62660c60c6196196c48bb73cffa04fa3e01010118462390641906058162784e13acebf92abf9670a92a2cb52029765da5235826098265d9c611846a5e00102042c581031d5bb46ac3916e9c68d7a9c89146346891275e0004040416160eeef6f676f63b0e5a0e660e668e9e560e1e1e3e6666161685e0004040416162a565676763a0ece76b62a76020e6a0e6b36465e5e0e565e5e3a5e6aca16169a865e0200020640640641821822504a24a20deca74e2ab65df4e22242ef6660ca1ba9661ba966d764a24761ba96696614e14ec65e0200020640640641821822504a24a2330ca703eab65df03e02a2ef1c20ca1ba9661ba966d764761ba96696614e14ec5893d903cbc0400040c80c80c83043044a09449441bd94e9c556cbbe9c44485de3841943752cc3752ce4348ec3749452cd2cc29c29d8de70feab598fd29ff1f1f0002010b0b172b2b2b1f771f3b3b3b1da3213003831a1a102b10431f0b0b43438fcbf0040508c1705c5314c5305c010240f01c170bc1500c03084050140308c0c04c060541553a537a6bd7c055c14085c5d5d5d5c3c2c2cc42c605d315011a10c7c347c347c34345c5d0) (b 1552 (p77Rp32 9 1520 32 0x99ccc033399c8f1b2c963a81764ad6bc240c8941adb0e844ce76dd6bb45ded17503ea93c 0xbf78001010705858a959583958b9b958f858a82888b8483828883828b8b888b828283918285a17ef0002020e0b0b15052b2b0d232b051f0f0814140901021401020b1714170202011f1a020b4372f000202020b0b152b2b0777a76f2f9b151d7b0d210f410d0f417b0d414f410f2b83410b1742e5e0004040416162a56560eef4ede5f362a3af61a121e821a1e82f62e1a829e821e5706821685cbc000808082c2c54acac1ddcdcbcac54742c5c841cbc1cbeccbcbcbd4c1cac2d4cbc2d0dcef8090020740e81d0da1b44711d23ac2e89ad51bb2943c0a57ea15c28a130a284e1093f42684d0985123b09d098530a6b5e0004040416162a56560eefaedf3f962a3b56021eb61eb76646b6b6b6061e576606b6161685e0004040416162a56560eef8f1e5f762a3b36020ea60ea76646a6a6a6160e573616a6161685e004104596ad758efa6ba6a9e583fda09e0827825c608209f583496599a4e0f0280308020080731ccc160d8312deb43c533d50f2c47a554930b4930b41f24d835c1700b42d5c0731cd73526f000020082602c0b0542b0ac1d02c1f0241f09c270040f0240f0240b08c01004010040f0240b08c0b02d4de5780000100106500580582783186386385985982c84f83284f82781900d83b8a181084d80080084f80280082800280280580582cb1b1dcf2addf80828b8bababab818ba08a0ba205a9c68a84040a84688404058aab8285840b8ba1ebc002040858b0e555ab8e8dd9d166d7a90a3c4891e2458f362448f565448b06759fef050030f83e0f8e739d336ae6799eff4ceff5fc99f9d7f80c013ac99264eb2657fd5def264993accf264b352ebc002040858b6a7d5ab7affbbf16be59f3ab04ad34b169ad65d61a226969a6a2cebc002040858b2aad587eedd78b2a755a36e847914a3c8ab6edc8911ead191162ceb978001010105858a959583bbafcb97b58a8ec5a78487a08687a0c58ba7a7a0a08795c1a085a172f000202020b0b152b2b07772b3b2b151d0b4f090f1b330f1b8b174f4f1b1b4b0f2b834b1b0b42efde01e10411658ead759e5de58b7ba11e8b4c8e88e3a288e5b45997bc008208b2d5aeb1db04b3cd00f2437893c93d72493eb1c778b32f78010411658eed75ce98b3ba10e69701279a78eb9a69fdc05997bc008208b2c755b6eb3eb5472df9493c924f25b5c30c30c924fed124b32f780104116ad758f5af5aa5af7d208e28a38b18a28f5ba2965997801041165ab5d608bbc75aa5977d209a28a68b18a28a6d610a2cc59665903bc000808082c2c54acac1c0c0dbf1d8e3eec546e6c0404042d34042d366c8c0404042cac040d354c2c2d0bc000808082c2c1c54acad9f5d9e3f2c7466ac040c043d44043c3d466c8c0404043cad454c2c2d0) (p77Rp32 9 1552 32 0xac6040c0985838140e071e5000a3cdd82602028882e0403027530d0280606a8ba6e71b 0x7df000858b0e94a8f0694a81326d091562c59f162d79d1f0101410170b8449e1b1386c0a130b8b4744d0e070b6650b85c381c0e8750895b0ff20def8d565e48947fd0265e4894645f8946e5d780040810b3a1e1c30fde3af168cebb42ecb850a1e18783041080a2cebaf000810216ad5ab0fdecaf16b0ea10a14b850a143ab0eb104d9a8028b168ceff4099c5dfbe002820a1400d1a143830654b89226c8840a3c4852e144890a14d9d38bbf7c00504140881a344952e24c9b32002871224f89120c1890a14d9d8cff2938ceed3ebcb37c7ea2cabb3bafaf7eb4b9cccdd6d9e95e1decfd9f01c034160590f61ec4390f21e09c0c80100e09c038171363c44f8a304e43c008010c20946badcb7d6ed73758e8f0102010081188c82834185e965f11a94be4129018aa6517a2c5e8bffa2d168b7f8bd06177fa2c4695ef0020822cbaebad34c75cb14b3513573d344f4f325144fac93534cb32e2f0000804020582c2a2b159bcde37379bc0e776fa9c5ed30a87566171083d2a5d07a5726251283c566f4a92c1696fbc000808382c2c54acac042c7c3c7c7c04241c7c040424044c8c242c04048c042c2d0)))) (b 1680 (b 1616 (p77Rp32 9 1584 32 0x8040e0c0639002010080402010080402f961af0202b07be426137d00c10e29c0201008 0x3c3cc3cc37800101010585838191959587bb819785818e83d5a590838d8585c1a1ff87c7c5e0001008040b3dc5cffb33d8ef67170ec7c6677108bc567f0582df695f277c00504148992a2cc970a64b89068c1951a0c1850adcebe4c00504148992a2cc970a64b89068c1951a0c1850adce95e1bf7657fadff7947be230205c1c1d0582c1e370380c0e130381c92bf0398c6e351a8d44e2353a567b66cf6cde00102042c58b0e14d9b1e5c58b16142a142265894f1c7972e5c489162e49df97d7cbc00bc0808082c2c1c1ddc3c2cbc6c1c743e1d4c84ac1c2c2e0d0ec3b13ddf0100e0ec3b09c691a43713c1f22c270344f21ca9064db3ecfb3ec2709d8ffbc3b3ed4e1e1e1) (b 1648 (p77Rp32 9 1616 32 0x9dc380206053d003037b4ac0201722f802cfb7005735315848460b060301c0e0082a6601 0xe2f0000804020582c4a4b25abf560f1786c4a1d1d85c2e771092c966b3b92c16170582c16630ba5c5e0001008040b05864663357e4c26471d84c321d299dc424b2594cbe4b0582c96961c86f000202020b0b478f8f078fa3133ba3471d07775b210f0f07bb0f0b0bfb4332f000202020b0b077383836b1335131a070229210f0f072b2b2b2b0f3b0b0b43bc000808382c2c143c0c0c348404042c2c2c2c1414047c748098142c2c8d0b8bc0002010081603a5d0e86070b8bc0e0b018740eb3478841e0f0396cb65b2d83c560b05a5de0004040416170707060ee6165a1638004a42565656560e560e161687de0041045975d758f79719659708e3be78f5d34d2597799baf0008102162d5ab561c3f716bc59da6160a13f06087562e09dde00c0580b05e0bc0294f6b62bc578193bea7ca78775b621c12a0f04ab6d07a0f41e0945d96a5aa23f6a02f05eb6f7801041165d75d63962965848b448e88eba288f5b4599df13f7c08010707412090984c26070d80c120f008c42a090a824d6030180c06030a88c0e0f04834160b4bbed3af1bdee3c73d47bfafe718f29f29ed63b58f69b978001010105838e9595a9a9bbbbf197c18e8ed98087a987a9cd91adadd9879dab81a98585a1) (p77Rp32 8 1648 32 0xd1ca12121227080c010101ca01010102c1ddd106d6c3c7141412cacec0ab0101 0x2f8fbe00105162c3871e3c593361c18f1e857ab0e850a1162df9d7c780041458b0e1c78f164cd87063c7a15eac3a1428458b7e7624fb893ee24fb651df8cdee37977df177c0020a2c5871e5c393064c28742bc3ab1e8d1a3262dd9dfb8bbe0010b1e1c7911e34885425cba10e1d0ab0e4c5d31e75c5df00085871e3dfff2e14b910a14e97423c7a1763cb972e2c5ab3af80040c1870e1c78f3efc283021408d0e4d091766cd9b162d99d0def8bbe00105163cf9f1e1df970e8c7850e5d087965cb97362ed9d7c580041458b061c38f0e9c583160c3a10ecce9d3a3c5b73aef80042c5830e1c7874e1418b0a1418d420599d3a7478b6e74fe1fcfe1ffcffb7c3df000c105060c183060c1810e1c8870e5c383060c587567587be0010912040930a3c1890a100a1162c4ab1689122222de9d77c002162c38f0a1c9850a0c2a10e1c2ab0e850a11e2df9d77c002162c7873efc383262c38f723508f56bc5c93b))) (b 1744 (b 1712 (p77Rp32 9 1680 32 0x8045c090535814188100402200dd9a640e72b95daed7a3d237235fc05aeb959e09b0ac 0x1208e9321b0340b04baf0008102162c38f3634787006cf07075c4af122fcab1e2448b3b01b9e6d9ff81fbe04008641c1f148a452071287406251080402271188c0e292c88c32194bf965e3f9aa384a397c2f8000041940580b02a0ac1581d0a2144058510560741080f03e03c0f86f03203c0c81f03e0640580b046b4be2f8000104a058160a8561583a08822058221583a1081e0781e0283e0781e0c8520581611a9b4ade00102042c5871efcfab76ac38f3e9d3a15e7d58f5a65399162e7a73af0008102162c38f7e7d5bb561c79f4e9d0af3eac7ad326538b173d39d7c580041458b0e3c78f164c187063d08306bc1ab060c7a1426419716dcebe2c0020a2c5871e3c78b260c3831e841835e0d583063d0a1320cb8b6e75f177c0020a2c5871e3c78b260c3831e841835e0d583063d0a1320cb8b6e75f177c0020a2c5871e3c78b260c3831e841835e0d583063d0a1320cb8b6e75d7c0008142c1c3c3d0d0c3c3c4c2c0c84fcfcfffcac0c0c0c3ccccc85dcfd3dbc2c2d0bafaf80010285838787a1a18787898581909f9f9fff9581818187999990bb9fa7b78585a175ef0020822c73cf3cf4cb0c7843fc33eb3e18610c32fb32f0008102162c5870e3cd831e04787004d08996253ab122448f3c79909162dd9d7bc008208b1c73cf3cf4c31c35e10c3fc33eb0c33e18590cb2f732f78010411638e39e3ae38eb8638a9c3bd67c71c6597d997bc008208b1cf5c71d70c71474e1bc7acf8e38cb2fb329f4ae9f01809050290ac2b4446b014050140599c1f02e934e65b014052744b1cc4b10c4b12c4b1ac0512c970ac2b40d4bc008208b2c71c30df6cb1c73c30e53e13c33c3acf3e50cb2ff0ccfbc008208b2c71cf3cb1db1c33e13e1beb1e12cbfcc) (p77Rp32 8 1712 32 0x26381a160f0e0d011c1a1614a10881035a4e175c3a3a3a474c030360211b1d19 0x325f2c8286d456d56d4894c8dd749137d1048c05f217909f807e09f801e2780189e0009426fc4c2c4c4c4c1c1c1c10281034244c081c01087e0803fe18208618218618e08e18208267fc30c30c000300004100033f0c30c30410400c204ca26c7b01f86186188204204086119e0000224000424780000890001091e00002240004247c000002110000104af80000042210800004afff0c31430c24cb08744d183323802cd091c0281238435093a8a84)) (b 1776 (p77Rp32 9 1744 32 0x290ecaa38100883c1654830421b0e864282d12834160bac48888330e06c2c16070446226 0x2c6ec2c04cccccccccec8db2c3201204248d4ccc56ed6c8ac88955488d9fdf200048206dcc00004dcc000013fc01404fc141283ff8080048482020983838380000202040201012106f84035984c201c098421e84c5474278002554fd501001229fa80209c8290510afcb3d7c080141a02c4d02c41104411645314c1b0dc3706e9305c9b05c41134d10a41114c531642914ccb52e1f23afc02050280426af57abc4fd350ba542233a09e3807078557abd0b89cbcbd118bd2dbedb2580006d9606edb240003658daa32889d52511341504cc0212a42b401492497cb2081b7c9648286) (p77Rp32 7 1776 16 0x827cf62a5d674a94a4807028ce1a 0x71f30000100001022980a202680000097e0860061862081020060826400f800100000000000157f0820c208208000004108100000cfc30c30c104104008332fc30c30c10410400ccbf0c30c30410400c1325f8ac036097c0509256b2421b54c4013054004)))))))
private def hot:DB:=p77PickHot 12 7 0 128 0x74541209809440e40c18e0818d74583b80a441b40d3910ac0928846ae47d3aa8b38b14784750aa70c42dae78947ad72b3930b20a809c39bb4808839f0ad399077ae03f2b2f8103a339d09043e4110a10a03960993d239c4ab09f08f0837a27480753d80870d34760c8b58b0b0de4530b309176c3950854aa0a271041907a0c308c70108909e09a07e3f18b509b7547020ab87a0a377e0930c907d08e08b70b3ee0c50e30867524343ef0cc0d208a0760c208208d7b40843f03ed0793ec0787b3
private def rpDB:DB:=(b 2400 (b 2080 (b 1920 (b 1856 (b 1824 (p77Rp32 9 1792 32 0x3d2c8bd162d1387ca64915a2d6e1d06a142d0c8650c0c0906cd43a052f8863e108783642 0x1954c34be11c7aad54500c04383c2c6e46e45a53a0b4336241671d9403010e71cab550f718a70d91fc1aad5494e82cd890569ae9deecb43f3eeef1b8e4c90a13080c0e0b443993016719b153457f0dce3978d0639a73c6aa84c2030382dc364e9baa13080c0e0b70d91a3fa3a2c64c0283646e45e56479403010e253a0b4336717ab550f2425c5b243595a4e25c36c54c19c56e8a94e82c7e8ce8d9809010e0b0f0d91a5e4830c54c1869c53c470fe65493c3624fd0cf48aa480500c0438337e0e8a94e82cecbad950dbf7f13e94f12cfcaa695920c4d19524bf100ced23a92014030178693f0db153063a2a53a0b3d09080e4da5a3038c54c18343c9705a63a672ebb3744343eb831c3fc3bb3e500c04395a3243458a480f434648c54c18dd487987b2e13f5a805ed6c82cacefcf108e07e13e114a74168418d5836c078541d08cf858ba552b231a142494e82cb0285f03f07d218b420b00d2d9a705e538f253a19525e4292014030102704847008b29018590ffc896f0a1a381c635605b804680a54821cb687c858f0f70a97720a0180810587) (p77Rp32 8 1824 32 0x2a3aee283d122122bc927acafaba2c7daeb5816e177e765a807c95fe311a256a 0x55fc90d060954b243419e0583406d61cbabf6e2ff21b153062a505bf8f3c9270ff0ea9202e73b813d082f85698d0609014b686b3c68306d9d0602951f879c83cde1e5cdbc97c634722494e8c54dc8347aa4802dc37c1aad549e37f1122b55735c90d734a47c43a9b440f81ff112ef425f10625a33be10ea6d1025d2c8f6429207279403010272efc43af28fb7339272fab55042baab9031c9ec54d10fcba69ccb243419196500c0409ca62572f6f4d0347cc2cf31cbef05f27c2cae42ed298f730f06f2e93080c02729a324a2ca3a509014a9347b2048a018081383794f93cd8afa511a1ec8e4fe0de5d08e5356aa9c8cd0ce551246058a8472db8d990f64130814030c0102706e00b1f2ca7c7e93c7b20a0180813834c858dc7610db131e2610280618020416c016333db0816698f641403010209729ab554336041da9211ca23c500c0409c130831ab065278f6414030102727f069325e393081403015e48f0c020b726a41d209450c6845888f14030c01020b2c1df872e19b12324f90dd1529d05b906998b924fa2324e47a31e47adef4aa75ce45c6b12e4374532a3d1452404a7416e1b921a6a5636893a0b0b5562415ca35a370e1b2478f78355aa929d059b120b)) (b 1888 (p77Rp32 9 1856 32 0xef694ac210d09844280d118ca171da34fcdebd0483c1a0d0f434191f06a0d3a112aaac29 0x1a4639221d7b0be25ae9a892918a1d6a491137bd67d62b8276316dd5f34fc396e6bedd5b5365828980c389501d563dd885c0ead54d50cdc5490c81995489d34ebbe632694d447f11c91050eb524ead80eb96aec866e2a486430889bdeb3a9b4a14eb79695feb15c56aa280618028e92cb340f414a01808727a5230980a54761d00dc055d35d6941edda22707209570a5093fb70172ae6fab55220a240f4a924a0180870c9c750a1100bc6ac0528a24b0918d581b8eea4f348f14030102706e0729f2eab551d954cbd43d3f4ce11fdc7fc1aad542c64376679e070de70ae74aa53a484c3265533847208671ff06ab550b2fd3b22bd33d2f594c7412b9d2bd2694e901d1f0c779043f4e539e74cc5954ce11c7e2ce62357dd1bfd81c37c1aad552f4d831cf1ca14498a058ce28152a8fc0e1b40161b55cb82e36641672a53a655338b0d222241631e30e5634f21f1eba2a53a0b19303153457f0df06ab554e3978d06720f448a3590b9072ebc3b553b36a481d0fc86c54c19d0bc83c63c8f5bde825c37c1aad54e8a94e82c59ce2fd51c90d0757bd070fea480c54c1934fd0cee4a65ce6337e0588cbaf40ed2f0fbd0d19262ff0ef3fecdf3ed60f3dc3ff21f3ac0fa9203153064d3f433b9299739960cdf8418ab0e98304) (p77Rp32 9 1888 32 0x1886656250d1fa5c263b4a91ca6471686c28413e852192313854ba510352465995689422 0x80a551658d42f434a0b864c2029725649df30bfc7e3117285e19f7dee500ccddea18c861a1611de6ad5404383c58fc2b01d0d0f43e102d0108ed156aa2806021c1e2c948c4a3ab5598c982b26b2e87573bc4c0918a986833bbfbb7b77b47a9d5aa8a01860087078b217f8f5fd99fcacd0fe33555aab9a5219a1d5c94c983d8cac5775fc3002eeb5cee9ee566ee356aa5eb0681e8af9c8cde3d928871aedf061c428a32607f206abc9840624852ac7f0c00a21c68c980fd3fee7ee5428a66ee35eb068628211c8871a326046ab49840632064852ac7f0c00a21c68c980fd3d44628211c8871a3260271f7b84c980505cb1fc51804cdd56aa4ce55e41ec866e2a480c64143ac3eb96b8fb6d9a03b5e226f7abeca86c9173b54404ba9ca018600870b217d9b95ce249c2741940ac2faaca0186008707f9937b0d2412ed31c91ea244940504a85524068ecfecbec72806021c1e2c4a42e0756aa6a1453b346e7a2a4ea54c98232c4aea4490a0184009290c80d4fecfa0091403010e32764c2ea521703b51f4aa1c4ec680870e9e04901a8baa1d9b975a1be1d524068fc30928871aae1ec5ebf5c280618021c2c4a42e0780eab56aa1e6a82aefb0fb0617e226f53a73e72652e52748652322be7233451717ac1290a2843abd8a0847221c68c98048923948c4ad254e921a1422ae511283))) (b 1984 (b 1952 (p77Rp32 9 1920 32 0x9306abcba531e904301dc08ba51070b85ce60f52a1c26370e964551b3385412412898431 0x414985638d79ecf3a4c05779308793d6f92091c75394030c010e79dab550f42ff18f79e73de2e181581d82d87cf5e70eae7e3f100ced77937878f9879c8b5f6a882907cc9cf98f93d6f92091c79794030c010e4725f2ebc3be6f40cc980c25ae96eb625d90cdc549018c89d5bf9ad14f99e81403013f0e5b9ac336247b09162356ba0500c04fc396e6b0cd891ec246d59a2681403013f0e5b9ac336247b091d20956fc6250ba326245eaed581b46746cc19a21c6833bbfbb4a0180873aece1d24c983bcfcad5aab9a523c87f9acde4f4e7e5264c029e4a704e6f27a71326014f233822801a6df23326013ae6029bda84c73c711c02f1f30f1d62a68871a0cf1766f1556aae694838fe32602c6346746c28cbee3e4397d85ff1b5e0c28060212b97bf1732601c9b06810adb14d82f2ca066f1556aae5f4838fe871efc67f0c008e3b8d7863f8c982486a2be72337b7c1852819bc4d5aab97d210a29d8871ac770f3d73df906815aab9a7b219b120ba7b1cf13f0f2c16a665df87552b67c45794901aa5ec72460404ae9f5291a55032f62574fe9480d447868c010e77f8b8eb11fe17e13516a480d5c5ede0ee62352919f861e0664c058ad4bc90d0a09a120f82b15345cc43993054bc94e3978d0a1b51aa480d5cc7a132918b9b3354324351022d248854ef0ef8096292035740dc89d896ba6f64337152406320a29014aa0c51a85) (p77Rp32 9 1952 32 0x5f559241a3f08980960d068942373128583e2599a44a1390686a862f048a466292f82c8e 0xd856e65921afa8cff4d34bfd0a305e0204f7d859f778bb4fd37284799bdd4d2fac2bdb6f9d0054e7d4a92130183233c66e254c983e2585da62ed78380813c2167dde2ff97f8e9a2d1ec8f6df790424f77ba1010a3a545282ff97f8e9a2d1ec8f6df7504ba1010a3253d79283c03222c5be2e701429000812e3dc5c94c983c257e5820514c88930c03c840261002048813687576b9608428b720287b2e0af949840380812e8288b69809d87e4f5f7195ea4c20500c3005eca85ec611ec27059ebf0584ad5445d46c57cc6793d7b9c21160fc676c24ac8909a2a10292222434ae9a4529ac23d74e07c5b0824e47adef458c0911122e21c6b45cc3d6498410abc493d5e17fa34a018600873d2e819bd4422095aa878e38ffbedee6b9fa11e82ad549845d42850cdd226c9ecd0188d7e8d7aa94457a14e466fa9d033179fe64142b01d0d4c0c17d3f39ca2523098406018087217dabd2cecaff7499ef4dd0d30af342265bc1ceb2806021c84959f4923344c18c34444808719bd1e10bce9122806021c948c1426c1fcfdd8781c915aab91e84b7bd0e286379a523f963d053f4120ab77cfc915aab91eb7bd04bcb79a520e3f8f)) (b 2016 (p77Rp32 9 1984 32 0x6b1189442a81e8dc9e521a924ae1b24824ca211d9c8d20adac50120f2296c4311379ba3a 0xf9f9c7c250a24f6d0e029e507f1fa112f9b1c91004081e859f9d565bee47813eee31287c131e26100e0204142306c289840a018087c032225dacda4370301c98404b67d00380813e7e6bed47a166e828d27e553ea65bec5dcd9becd70b8223b3f1e71b401260320e0204c016314365ad0c9840130053ec652312820cbdd1ec0d1c91024faf54fa9480e0204ba0af6b430be10ef0fadbe31e0204fab5097954f8312485e47eaef7c797838081153e0c4920b97f0ffc88e9f6f101e631ee25ba0a2610043b615b98423e9f67d0048380813e6fe97d34d3e861751e611892a7e0817db798fe8c7a3a440782cd3e74984012e828e97f06026be7f67e176cfc784be6f025af9d009840380813e7420515c8a9eaad70a7e081e51c904be6d2bdbc7813db6e82a78cd3e67e57d372f47be37de493e0ef9d0098403808122ee167defdcc216beff9730ecdbf1c179cb73de1d5240f6d9695fbfb0a2428060253a0b05539f3e81b9887f93769f91c170a249cb971171f6d34f4dc9f1e0e0204668676386772519bf89633260f0f73488f2cd10a6013e3c18a38b50af9d009840380812e82be2fe0fe27dcc20ebf5c231e9d50af6d0e02f7932609d7507f1047a1a3244a1f0ff0bf06392083501d95c078363c15c4b3f6712d78a4c1c05babf06d140a80392200864c17010bf4bf813295d76ff7d76d8bbcc1bfbe95e0e0204f770c64f7ff7308572597e3dfc48206) (b 2048 (p77Rp32 9 2016 32 0x1c20124363f19a784288974d50c60245851a2d13d527e2a2d8dc5633048f4e82a2a98c4a 0x1358da50a08020d71a19888f0513080701027fda1420a1d1195e3d74802021538a4c201c0537a09ff27cffdd080855c0b8023c4c201c3004082869e9bb1542c77fcbfe47b78f42c822e42e851533982a4088840175d2e7f88f3f5d1ff4852f070c01020b112d1d418ff7b41f2c0f6c24ac897f5c575a15d473919a2837877792036fed2eba5c38be01777e0ea963dd7eba32a0a5e2413bb0b64c1622641476a40888401328701020b11152cacead3fd23c1c04082d08445ed0d710b7a72d08fd342c62df7aa3d906018d848251431ab005fcffca3009cd210e48251431b7a3142fc397901c300409cd29025a39ab10c28a66c9f1e0e0204e0b34fe38bbfc9fc5fb7083bf4c7bebff6413877f6d4903ead53efc4bf87f17edff24212fdfc0fddf9e6680d7a1a3fdbfd9859fcbf8c1d1e0a240e0204fab54fbffc5fb7fc9086ff7709c2892035e8400a78996dfc8508033a68618119b2ec78380812e82a2eff24d27e553ea7f17edc211fd71e04fbd74fd5fc90834fcdfc32e324c192610c170a28060227f4f87549028b723dac4bf4479d0c112820d3f37f0cb92bf1f0bed74328066430bef0a022ff3efdc2951e8a01840089c1524bf30a547a10280602342e8341c30c1f6c868b371b320a02c016308364c211260329afc738c1b1e0a26100e0204fb7859fab54fc3c09608146700c8a9ead5302047e08270449203553f0d23ebfef472440380a5bee47811291fc1d856e61087f1fa91c910042412f9b40f4d34fbf859fa54f99e2a7a8624a9f8207) (p77Rp32 9 2048 32 0x984c3cace7d687e2226064ec8a3aa08c2308051870f3201f8c8ce24320403927ae10268 0x103d060760f5d46a852cbbd0b698012f5c789205676118041662a6734a42301aca35244ca8295d5127ac170a2481ac0bce6a13b18b6816a1d4e4beca551e4c06326073484b4e9bd90cdc549018c8294128f502b428a1004ba9328d01aa85cf41c216ca0a571e0614734cb257e8206664c103149e9240ac601173b10a2a19b8a92190c25a08997a1044d830d3f6a9701e528503e5e5a8515403f6b960a5abc15e18f2f0758340102397d20c812a12ef47838600811cd32d0272412083a04a84bbb1e0e180204734a41209190235e6ac39a52050783db081c3004086de7a285f82a0825a1cf58142603ee82ce0d1203b019485cb22ed9623d90a4801c04fcff77f28c020b21112b3fd5fe67434a67b3574230f405d68f17406da1226fab54808a1403a342e73890f5d195051308070c01020b113fcc520d2c78401058886d4c79504141a5d01780aa1342ddc29792261c3004082ce8d483238e910a33a88f2a0802110a0f0b2bff4026100e020414809bf0e02266568f23a6e9003808102021456030f0e186a0013d34d201e3c08f6d806a165ff6fc37e9645da7888513081403010a1100b1a2972895ff6b191e2610047a6a176012fa934803a06025a39f0a0732c5c792840106da3403e8028701024f1173e5c3111e0a26100e0280182333ffdff73cffd7d08a2571e60ecd5c585140317400498400850dc3b36e2ca01ae342898400850b))))) (b 2240 (b 2144 (b 2112 (p77Rp32 9 2080 32 0x9048dcd3424ac7e321420dc51809260543a261f543024f190d6123d888655d0d06991de 0x1a360c43830b2f4d649a82ff94565c94e82c541cd98a829837e7180b17054cecf243476971e810e0f431d8df94f062b87410e2831b04fc76f096873d60ccf9683bc9c2c2e8adb1067839ae3024984038ed28a1f8816ad64904860710bee31348378b399921c94e82d0711b32c3929d0585c247fa17c38f34fa9da4001906b0c76302e83b3bf19c2d1fe16b249c8f5bde8250428ed0694cb604430c174700a18ec6fcc64cb25c25a74b3adc19d14302df85ac9265324dc87065e47adef412793858529d1d12cc5e8315a153831853e998a0c2b905f347a6ec2b7f1d2998ee82c2660a53a0b7f1a0d6ceb656d0a920127f0f05b58fc10c5a09f8509391eb7bd048df03c5ac750a0b276516820e8ac76431d8df82ea7c15d956cb782a93080c414d9523c1c1534fac13e09204769224c06040c825c3319723d0550a79308070c0102407e89ab2a844288659b2a4783808128941e5c44542cc1442e210180fba0b383428997106ea41eeba7165d2ae41357621450005dd5850a09220930d58342e5fa5c76159c9e859080aef49078291833464c1047822c104ed302b3b087010b3f946011cd3d885150430887565502a0f2e0a8205276116666a0b8a5c76159cd2859080c10429ee61480a4aa2f6cbae829717b21535dffe1840fce6275749ec0be5977a3c481c04e69446c0afe111303945ca21c6a06e64c0300885150293b0d15033353fa422e) (p77Rp32 9 2112 32 0x1ad1a7c130fa71306c3e340d08f4a991b4f6141c04e76cd07de43221ab96e1f4ebd2c444 0x59676b3d2414169dd6a64c201d9d0bb428a9a326085a9da608600a819a1661538368e1c42c60b276584bc31d8df8520accd985ca30c1ee975b250cc19d86e48299db0ccd5b197130876074d193042d4ed230043940f417e16e0c52a2dc2f7667a5d6c943278df80b7ad849048b838e208f9169ab495a9930807010c0e410a1a41bdab39085d8b552e82148a857c642b4e0bbb75ad92723d6f7a09351d06520850df2956d8ca64da2f59865dd8a75428a829a3260855c2a68198515b2624a86490bb91eb7bd04a08bf8590972d649391eb7bd0492fb0a7852c11da2c8e092de8594c3d9286490bb91eb7bd048fb57851973cb7b10a28528198ac4b6fe975c2195c3aa48068863850ec2b3cb613b0999a3260a0665670c91432dab4c2a61dc3aa480a2b42cbd3498412e668fd72e187a0c4427d6b84dea64c3a2fb884da425aaea110a7973d0498c7c80a9874ee4b13a1bc85e5685153464c0285f9cbe45307095484f64d1928ff2993aa27649c24e4261490129d059c36adb108f2e0ce80dc875b263242361bfa0b27633b2bf5190ec890ab42456a24c201c303885f14348378b3c9c2c3b108f2eb6e80e0b21838f58d070e021c3416a69f3839853d3022c22e0c2c93bc4a7416fe2e843c1e6096765863b1bf21e9ac936abb90598e5c153456c2269929d10c28216216436a429e1649c1be0967633b2b55cb90c70854a7416fe7e3b24e10707b837fe1841ccb82a6767921a3b481412cecb0c7634a7416fe7e5f225427a0500d081484c1fdc3707d1a513fe1801128e0d297d721bc9c2c294e93464e73508971da7f858b05218d378ea1457d233c6)) (b 2176 (p77Rp32 9 2144 32 0x101624c4f2985d9661250ec6ed39f3159aca093f4821b0cdcca83f55b1df8917789c9822 0x1b38f0b0722d3569228b4b87d9c4111b0acf29258865e1f30e52a48ec83bc31d8e1ee169879c3c61de70f275ad9243b61ae2904d617bcb50a2a68c980508a66c3c48be62594c10a13cb860b6159e524b14319a30bd68e3871f102d5ac9243b50c22805049d26d7c04d21661b276b964026d4c9840380872085089a875af1930090de5ac33428a12160567e987395410429ee4f0e48c0802214540a4ec22c9140ccd4a6f3b27d1772cbbd1e24815870139a50a2a05276116a0666a4e6f193080c024426be08214f727843f76f0e3835c31d8c9391eb7bd04a086710d582ec32e09f8513b59870c67c2d7d6bab90dd38793ad6c9391eb7bd04a1af0428a5afad761afd8b10df519ae2165490176e4824308613a1c10a27b5a0c19c94bec73586da9201c3c9d6b70d714450fc40b56b249c8f5bde82485d8262da60a05b0d942e8b04b590bb9ca0594c99869b25611fd01b90e644a740969d2ceb619069f85ac92723d6f7a09433d7219b0cb821c31d8e0d62ce897e8f25c4929d059d12590d1232544929d059ce2341cd2fa94e82c1538369da50c3fd0593b2c31d8df8fb6b5b4c0b56b249c8f5bde8e8939afb090641a50baf270b0a56a64c20710c985ec1dd86e48241c310750a9c1b4720d63d0c76379fbf0a67318b300b90c7329a5dc9209070c0e3cfc5338fd476a1a0355127af4201860d45862a44c209218691585f94030c01604b2f6820f9140ecec905a18291112141ecf490503) (b 2208 (p77Rp32 9 2176 32 0x20acceb005dd69b8b6c5c8cbe16309549ead6409cae5c9887d0ed824a945e170d2312e45 0x9433c2c8515fc283f0e92acd20dec0926100e18021c428a71ec4e54900592a66c3cbe625948b3a261aa54902864b6dc8300c6c3c86a95243c9c2c28615ac92723d096f3d0d80ca685bf8ed72cdd3ba12564a92268c983d37b9224af4b4d89a9c44c608513d85679492c4e0510c6684ad48cc84c07435d0a2a592bf0e31cb64c39ac336247b34580644cc6224312f828f6159e52384b138144319a449e68c983d37b91e9a2c06224312d825e9d5092b25491053464c1e9bdc8f51238978e0c449451389f4c2d9310de8c9814188b0b9666a9098964af9cd7d907705d8851505d3c1c18866c483b6e606fd072d1611210c64896d10b9666a44ac4ae4910eb5887311a61ec49c7061092b25491053464c1e9bdc8f4d1611217b633260796a1451e37e02de4f31d05862c3fdc46899303cb50a28992246c3b890c4661fb043d3cbcb50a2a68c980488c2934617a145443623f05350111b88bc3ec921da2886159a43e50a2a23a861921a4cb6829a8088d8e0143cc921daa616c141743c47167a0a1420a5033351386f1172488187010e410a13276b89033b1c454e427253260868899308031a30bc5199aa090a2a21b0ef3824876810e4415e8c507c8511185cb33530e49221fd82cf2d9a32603749907d83fb36f299aeadb050735f6833865e1f249d8f2d9a3260570d61d61cf2d124508d806361e442c2c7b8410818d5888387414394a92118836b1b4c1099df00aee4502b8c590e021c3259d9243b612026a0a5850ff861ac3b578380870f1b2d101796a14509241f0ff1b28f192574206) (p77Rp32 10 2208 32 0x1587b244312143e368781ac750c0b528cd92046d1b47c8a88207c2711d70180c767c290f4f40b841 0xaaaf41c1a3240204442226215cc10ae324344517b8bbbfad2265c42ad822616ca2f2c54c56de21e921a22363eb08f3153110b576c8abe8856f921a6241082117b1d5cd91a156498500141be73aa07cb6a44b5171c4145207cfe1845b49840601a30e28808117b7a7738b7a6052903e44808108850cac63d0891148126241082110a17f39d503e5b70a09d800a2903e6f8bf83a8a1bce84a66c3cbe62592e745949391eb7bd04b520a1ca549028a4a2831ab0fe57349fa62cafe9874a40724604010fc4b81d2e2859080bfa4282e30e58a0c6ac3f9460121ce55a50490a625938b458608529831153d4fd15f483699153d4917cc4b29827e8af8a179128c5a0a27228c115d8adc4dcab4f24e47adef41216744c354a92050d81e927ce623514f649b6ac9529756f49930387549015b622b30972a7a0d1a5f62a67868b8b69248a8c11cd7da19b120eaf14d8a0c4fe27a94e82c851513b89cbc9c2c3135ce54c55d2e29cb8aa993005c4590a2bf8ceb74e485ba680d540e867952421852de2c3c0f493e7311a8a7b6ad20a9756f49930387520ec93524056d84a7447e9d6629a8bd4319a44fc7060590a2bfa27314b3644962465324260277d84dc25aa0ed17a8514907649a18cd227f13d89ca53a452c5bf92ad149fcca257b24fe919e29b1147340a99d9e2166107d1a8a2993074450ced2050cd914189fc4f529d0590a2a272f270b0a47f519319451804839ae21752de2c2dc25aa41d9268633489fa53a127627a8515d01b909ddb263244e459c8218bc9d796a14509c8706745fe43d045)))) (b 2304 (b 2272 (p77Rp32 9 2240 32 0xfa5c261f1886562b709575148f0987c93850987c3e130f04c3e3e1d17c343e10b6d4823 0xdc76b1851bb8db94076a302ff58c38a20a040eb6225a3e3720ee2b5842a1614500c043721580ae1b7adbf06048d8ed5d0535ae35b44b518b0e2b24423dc51b0eb64e42795f579e0601812e829ad6446918f7c4e11c1a860d709bf1f4846a1f20f4a2f1ab4e28ced4605fea1408bc481d616d18b0e2c4111a468631b187144b5411dc1b663526db0a0e1002504e8d182111a1d1a736bc664daa141c2004a09d1a30422343a34a0c25a10c2a32144c20500c30044c67cd83386c53699b0e3331958c8a3643a3c1d504f08d441e9b2d1ae0c09b51817fac61c5105075b463e3161c588225a9233a0c8ec66c28532a38519707cf9e3c28c9830928410b668302463e208869d9261018044e1ae74e3e4c201c300408b04454c7d7056ec1f21c04084434490a141230648b0a7a0e0d18146407dca78044feb489a4cc90601031922faac604b8614f41c1a32402048bfa616c889feb187085d0523a43) (p77Rp32 9 2272 32 0xcb9c882252cec544eb4a88261c0fb9a92bd09878b060308a220121b1f75aa75a04c3e13 0x5790a0fb87df2c84f2beeb1de49e3b41c216ca04014bc49600c0844b468f888cdcd9c7e3f214b00035c5850a07b3c380812e829ad718f88225a8f1b40947d5f1111b11f34bc83e5b0b0314d9c7c4af69a510045eb08eac63e208969f36ae829ad6891efa28f1b4093d27e4c203026c50e02048c7c4112d111ed428a11caf3b574140f96c2af58112d3e248534a211b53cd60c8eaa47d310620c091e368128c7c45735ad1238f58503e5b0abcf0c8601c300c096d455cd6b44463d20ea63ce16cb86dc2a04ef0e10023646202c7ed5d35ac29301811108b30ea619cc74691e367823c2851423c76e3b31d7daba8eac63e23a9752110e9400a6b583dcf66d85444ce63a0604a22241ebf1df9e0a4c0e060204a28da9e6b111b2310661d4c3398e958ee83edca921661d4cb26149819cc74004fc1d4480b22149819cc740056c8c19cc404e90e02043a222e09a35004123a254b8e7a60313f639a4d1da27d850701024605feb187144446c8c19cc751cb206f5b41b72140f93a141a303b45090a0e02043a227fac61c511bb2638a5038c7c7249ff1c12859424a0f1bd8c587162383aa09e0c83d8da9e6b6d0507010246ce312c898191878c0bfd630e288896a8a13b574d6b0a040eb622ee6f7d135b42ef1c78dea140e38a5098ccc6ee36f45b574d6b8de8502075b112d231c30613508a146fc1)) (b 2336 (p77Rp32 9 2304 32 0x9878621309878da32248bc72413004c3c590984c3c1309878261e09878261e7b5ea3019 0x123d07dc962c2b3e140c249c348dc191a83e74f5e15858dd851148c5b9e0c0879b8e2a3e4380811385b320c0874446c8c4047c9158348a44b0e153c1861983cd30a280602443a2244a14500c20048874012212a4460fad27585354289840a018600910e8b90e8321b07cc9eac290b8321507d49e5c290883e54f4e148341f227a10a4120fa33c98569d793240a311817fac61c5147dc896a3caf8891d384f82341f09461507ac480cb03b444f91fd39487463f6d6f8c49f461c512d2f0758345d0535ad1370819383aa09e0c096c186083d46d891a4fac779900c6ecb06211ffda2d6875b511015f57892c01812e829ad644b484f423be22393cc283) (b 2368 (p77Rp32 9 2336 32 0x45a30b6391804c3e334d0987287849b0b5e21127759090987c42542f153d619244996aaa 0x57f0a5e78643018063dd912d1a3e49f410f9c53926102806180229f855c26fd100168fb42140d3c00f8892799389336c28a0180a78793aa3bc98a049398333a8e10baf9ddd1af3825e498c2da05894126d042d7af265834461c112173635b1e1daf26101804221a4cf1852d5870116a42a2e64c203008446f014bcaeeb42414bc1d60d125148a2223bc906b75413d30180811b830f1d9a831721562ea25263da2806028c38a02e711ae48f8ba855926140088c7a69cffe0c52d8e2618927c6d64bf25d3492593b76a302ff50a688c2b71e3b34424b72078ba8701461c5145cd3088d9188330ea619cc751109f04bf35b98e84aca1413bb6923a6422445208b30eb62418c8288463cd8e6937c92c9ffc18a5b1c144c203124f04688c2b73246d4f35888d91880d2497b51750eb68c0bfd630e2894330ea618607511653592bc94d07e7510c208bac61c1a553398a5a144c20500c3005251483a50007c6e4aa0ee5b59c2a6e147425449fa5e522a4c2030b044fb0a280602443a00926ed1522790fc86642720f9058d37e56b8ddc6d75a492dbb92392253ae248b22d3a99674b32f80c752274c2d92ed4289840386012d88851a230adc78c8606c8c4121f90cc84e41f20ba2bfa89d05091851e94488a4090f512f2bd60d124391dc8e4f371c093d233917c87e433213907c82c4a36a79ac746c8c40f8e59b2e2c6875b46d4f35b80b12140c0874446c8c412414e47e5c58d0eb68da9e6b701624281810e888d918812) (p77Rp32 10 2368 32 0x14464994520f06f35cf01048e780280e8a447c13191b29fc1307c390c82b28d2c3d42b08a0e16449 0x51d0a261028061802442af2ce3ebc9154818045822142b4a9fd53126933de874d0e6729fa1f69f236e57291b0a5870f83aa09e0c779d66e0c3c296851308070c0149452089f255f1cd0f0c8612ad94fee104aae13f2a7951c994122e71817fac61c51752b7766bc3fad22290243e295ac5bd042082f123c773959ca2c602445204888bb663c80d7a4fcb56d71525625c4c2016d3018020484488a409112d17d6a88f183635600ae829396091901f729bfae1089102163c0488a4092f44428a018400910880a4cb1c80b6b53e2fa8314c0204a222143b494dc9953032552803eb3e46ec63ca4a3f568104ad9c96024a2911d2638c0bfd6b939b6448f0a0e028c38a29c46b89502a25e5790aa3008452a788bff310042213c092d32184a9468bbc5eda9e7738b7891cc4693388d8081288885109509434a1e1529f0e028c0bfd630e253b09f225a128c2b7cd11f24d31d25148048b9d1371bb061562ea252630e0204a2a0662a0536e83463cd253726f544bca376711af18b0e2863249ae212b672580928a4149e3a4c740bc1c3004091817fac61c511f112d092156a9f329994a8fad1ee91b3e18574f83213129394895fc2a4c61d411817fac61c3e4a3e50aa8979263e928a4462c38a44b5277687810189e938c9768a497c1d504f0604b66e3c643090fc86642720f905f929707725aca14f70e100204221b534380810885934c7163e09eda6ed3df87441a7a30e0896aea51b28b04a20a42714ed7860a8325793cce46b613ed07576406d60ab84df820fa64c65918714013bb644225a7a5124db938941d1ae985450a4c2d94a1c984060f7a13b029e44003bc902d2f25728060212ed428504941949c9f327768938ca063a302ff593f94f637727b3e78e0ea8278349452028984060108a4c61d6d1871413d18b0e2c87e433213907c82d6a4bb44dc78c86124bcabbaf3c32180c0302112d1543c28a0180911f0008)))))) (b 2688 (b 2528 (b 2464 (b 2432 (p77Rp32 9 2400 32 0x4e2355b043d4318c814bcfe303caa9dcb6a7a2f2c72891f889ae94c0bd5a451cf04908ba 0xee3719bbc782a5af79047067fca6c410e888b0ff85760904782284065ea1444f08c18344077c26308d4823c1142021444592f96e3c78460c1a204ae857f647cf044dc7814e1d97bc71c512920351d065259f2f508d41e460c1a2072e25b0297ac1a1e1188001b83068f0eba161d91f3c23060d103875712144c20300871444483d52406a3a0ca4b44235079d978c74bbe5d2d49a294967cbb4235079ab2a92e7460c1a204e98b61e052a2f58343c23060d10001a1f712d815649855eb06878462038006e0c1a3c478f0a495a603052c3864c30200925da241eca4b44235079ab2a92e18da9e23111de48358306a5d70590c14e83292d1be1a34974b52507eb8908d41e0a5e783a180438a26acaa4b848907ae50bb8953f2a8002eb91019aedb8f25af78f970bc8af45018202152e51804971c74b8608a9844592d308d43e1278460c1a208abd08d40a822bfe5362092844285866e508d4067fca6c41088b098228aec102032d308d4120a3e78462096f860d1123b7f58ef32dd8c4c64b5ef1f2e17906080851f3c23104b541130306a2135e44592d1088749dcc7a520b5a6e12c96dc11525614b0e193080c4b6600e53f488545da36fb8da32d7bc080cb447828f849e199a918808b83aa09e110e94c06040c1a41edbb9c28401940b0788545dc13d3068180811b8f3e91b224f07584a093080c49b46931064e0ec8582ffb6a3a0ca4b457123c144c201c300408714444dc183478bc98e40e1c04082518541ecb3e30e28a4c34075130a68786410223bceb06184ab7708259b1d09f8b9c98c38081282302ff58c3895cd1487e433213907c82e54ea12bb9631e9a334965a64aa52b672580963caf47e2d020087c85522a09c46ba8442f4ce5421d6d2c92ba9695b830f368b4614bcf0c860300c0844f8b52326100e180204227c2695cb1631e692c33fced1effe87dabc3099709bf1f5870122462c38a18c92a94ad9c960257a3f16810043e42a9150284e235e2289a1067147ca432c10a5e7864300e1804b6223aa094fe78293a57f289374b408031f3c321820fd1010893) (p77Rp32 10 2432 32 0x37e050f41a06410260500f4482a4cb7944b0601f0ec8c1803b140e40386f911e9040310e5b34283b 0x37e38d3a0c6d64260ef33933d46d89093db25f32800dc788c183440b6d8ccec4922d1129908b1e3a66b333ae54150f406e42961c30ae9f06656b85de57cbc31327988a920351d04e02c27c24f6c97cca0004ac3767c56e3c90980c1ac66729c1b899ba70bb7688170b4e0ecd0a6622d18e996a0d70a13f3216c4ccbc2ba7c132d30c1a4ed00e021cc226c98e996860d610d65860d6807010e6111219c7d286741994e01c05856250306b40a01808011c47cb3e48d34d869ed02024a09795e1814344fcaa681403012b3259918926ba64331f97488f63a63ab88d3157af858630bbcaf90ae24b023bb25c48e052f58341f093c222c2d4ec09213012b0dd801f15b83068f0830909816a8e060d2700116b8e07b861530a426058e183400359a3931b98ca37c4a62e7cf121301834007484c0f2470306800d13f2a85484c0c5c306800690981e58e1c7d6030688906c97123814bc1d60d16c9931311f9f093c2349d9b8f2426030680198e07c0f15b0f2c930a70008c18344064c49715b1304544105874d0e67290e8a36c48d6f1d30596bde411df2e179080851f3c234a4bec88b25f31b5e80dc852c387c1d504f08d44c066e3c3bc906b060d4c365e64c203009bcc2c41a6eb35ecb64ee70044592576c4c11479abf30908d444105ac07bc49b8f260f1d305979cb5ef208ef970bca6030204065f2147cf075292fb0c1aba07075f830211160baddb0f02800b06a2b2d7bc495852c3864c302024a13038c48f464b562135e779d697f9b8608e0c081010a94222c822cbd530f9e11881f2e17997e860d5530196bde1f21dfb8b5a14ff94d8911ca7e910a93f044bcc11d7ac1a11b6248c40ced17fca6c410885)) (b 2496 (p77Rp32 9 2464 32 0x1f0b82377fa10c334aac04c3c1c0f0689c1915046020d2f84470281b9b118853f4b0348a 0x1c4d42213a6fa0037112c9bd8009c3c2d02873987cd17a037212b0dd801e153018e53f41f16e46d893c231006ae3a6ef251486c0c1a3c9a693080c283e224beee6ea5f73bfa800211e6e27d349ae6b5e8052c38612b0dd9ca43a28db12783bbf075413d301907b35b982cd3db0f1ae3345261018460c1a20e80dcbe225f7e4bfa6937350001afda807b13365809b188d42348f0a83d0df9d2d90c0f7736f84f9a4d866be5790a063bfa84924026ba40f888f4db4bfe1d16c4cd96026c623508d23c29f1d3d07a1bf3a5b21815e4281a49335d3bf801decefaa040f888fcdac1c0b3690bab3670b039c1c2dd1540bc9b0baf801b83068f09e2aa01ee0a73e2209c14288509da0a9ac97940108f3579a99f4d4668e7c741aa35c49e270f8ba0500c04c7c06214176828a0180801f26aa55eb0bb8c26615002c17b8c1e60d0fa85742142c342ebaae85b02859d4288dc1834785c6a7c24f6c3b985845a4261d42dc18347874623e56cb83e7846209098006e0c1a3c3fe119b603e6426001b8f1e118306880e9d343e80dccd044c3709b912f971f093d73cafa4260025d378ceb6c6e0c1a3c97dca164cfde9e5880a5d2ef26cbe8c5871622426001b83068f0f) (p77Rp32 9 2496 32 0x5995c1e200987c33901108034100906442b51004c3a1e410402519230c47c4b1b064b411 0x34f9a7677a87322b83dc7ce54013b19c7c9442e6a0187ceee7722113a9d9887ca87fe833b70fc873b5077343f61403340f6266cb013af675b2184eb67af27533a711498ce74a7498922bce8e4ae5c70a002c41f9526567428739c7a3cc1a4a2173508e856f0b849d5885429e3500e270676c1def101dc92a3a1273e457000b7a3643a339d11095164e5c3b33959c99d1f1795160939b06099cc85f343b616a122b9ca7e83e28db46202a002c0f9990d832521441bf5262989d38f928a44d2eb973caf9b8f765296c3c3e7846200c1a50d0280602007b7db61e2800164e347df2d878a0002c1f4e9c49d00100d8dd4270e0059385201e0da800164e145832a01e54e0532aa0009939bf901186c1))) (b 2592 (b 2560 (p77Rp32 9 2528 32 0x8084768d1d068337e25234424b3d09856114f05ca6eacaa70d830dc048c4dd1304422ec 0x4020ea51c2c1354ceccaa7f2002f8473a6a71c009fb879e7852766549ad88367ea1ff4c887dc49e1880b568e0738dfe3938f3dd94a63a7de2379efaf58342c0f8c4a697349ae5cf2be43bfd0f85b8f02349d8f8e9a40a121301834013f7110c88a7bb9f6800d3a7d644121fa645f26ea413e900423cf9ccc0238a01e191c50002c423cf8c7e2a409e9884c8a74f94baaa0013e32f7a980d4049f08e28160b85c19e6cf76626717423cf6cefe6872a1c50007c443b56a015f73ddcdd5400081f11088e9ebce4679a68d6c9bca87406e401b83068f279f349987cd142561bb5758ef33c53c097b67165ef2c9ea894d267a21c5fa1f0841f1d3c6b40a107bdc609928e91e1498411e604300d34b41aa800104ddc5f72d695e76828a01808f773d35092490001fac7792e8804e2d0ce8479ba90131098fae4c68915679b9445343894a63a7967bb9e4cde44a697349ae5cf2bee80dc852c3864c2031f43e16c987b71e1f1d348268a1834a1a012b0dd80550e60f7113c88e4517c3dda3100013945cb2e6a1ce7231d3c720423ce0d31908ae1854867009e0be21dd4b278b3c30ee785744287331f95274efceef2c013918e9c5eb1de4824a217350423ce0d3031916) (p77Rp32 10 2560 32 0x98191dcc00447804c1f91c431608a1bd4b16421204382c43b1a81919ceb894c10f41021c520480f 0x82b43d000e099607dc42321090962132743946204e002e86e66dd63bc90bd18d166861147b9c140081f11108f4354781850a68668efa16a3101314080c0300194310667d33614f499a6213a6fa9959acb7ac85a431a16d0ace528db423d09e68e5c24b03e39a4d72e795f052c3864c2031f43e13e789098c23bbf075413c234b393068180907b35b988a320d470838866669449af83000d8254309f26fe9951ca1491eee6ea77f2fae1073e4a3a438a19cf8886d09485e3985365803bc906b506ca9b697fcd2846d890a5870d90c10eed8b2bc8503284d75f110ba29e5a0fd0762132a3872946da310613db820d2494e9b0be2250848ba73ca024d64be272946d973c00b278735f06462f08e2aa09e94e178aa8112ce528db4f4c42654713889a7bba0c9d61102107c7282f413c21682a66b381e1671a37b471f110a83aa01e5104532e4179c3a654713b089fa394d03e68e8db121f0b64c3cf9e1188268b213012b0dd8037060d1e2f40d3789bcf2a80f3fd4c8cfec8b31d3f311bcd2538c7f5cb9e4d97c01c08e3924885d0e73df5eb0689a5ac07bc4a4261b8f0f8e9a1834413f19eccc3e68bd01b909586ef3ef87953ba22b00ca9fed02e8121e39e9d995231026467f28d00e8021f52a2c160f07ddd014d464599ff88651880a800b042e6500c41e754010fa95160fb0e17741)) (b 2624 (p77Rp32 10 2592 32 0x441b334130781e0701e0781e0781d04c1e0781f0643d184110a03584ca70646d044fb044202b838 0x6770a8ce541d1e68cf45f32acf1dde58c9a6512a004f4c42751768ab1c9934a8ee0e75a3a8595e8e616568e217cfa378593e8da165ba35859768d2143a6630a8ca0c05a31859668c216fb9a6c2cde541d16d00a4072a0017ff0049185ed3bf4592aa2b910042ff5b0f0004ebd0e6d878002cf2cbdb35f9a1989cf77451394a36cb289342f495ac0f8eb973caf8682961c3261018fa1f09ddf83aa09f35b1611ab61e0020f668e8f3129a49f3c231020d740a01b29d3439bd98c4c5f2499ac97cc0289e4058847a269de0d102c6e62da25a3104538c5640005856290a25eb1de6402500c209e94620ee213c4427d38c4b1bba23ed5116692c86000c42b0a8867bb0b80902758ef33c3a20d0fd3268c41dc40ba1da1dc00fa1ccd7c1918805) (b 2656 (p77Rp32 9 2624 32 0x1806425d2089c432480984c3e1e0f0783e3b088478c943904c3e430ce1c2212140d84211 0x73611a4ec002c3d2a0e49c2c96f8894b7a5a99cc4a94334932fa7a66266ada4e88dc7268e2c235581f1a7462c38a7c30ae9f050eff43e108d23e7846209098006e0c1a3c76b31f8535934286c69674b133c8019eca89cc2881eb50d78e6695e5400352b42a55830174a90b22d29c2c874a50b24d28c29ed323859c68fe0149f2a174c85a5c2c7a5947b3ddd2668ab1d4539a38b08d5607c7349ae5cf2be1a0a5870c98406383aa09e8f3394fd0f85b0fb40a018011b624f08c40dc8353cb66869314c064ea4beb1de4c9a54004148d0c3b1ad25674a743fb2aa48a01c00b0aa49833569990b86a49691e540058363b2c0e9174896f8a3d690f481a3f99be8fb4799e4f49dde58c9b1147b39487451b68c406532a3e24495a6032751763932618011e410b60c1cea41d2143d13483007c441741be22099f41) (p77Rp32 10 2656 32 0x25d131dc4a41cb018a230f8450641a1ac9c06443044360e0d94686717c3d06c1307c11045ca0b471 0x8808d25a040707af13f2a94fd12a7a8b4b0a1fe9a27538ea404d29f6e0f1b38f091f3f22be70f7a88136486cd53de9eb812c85d1666e4c9840386008707b0190c29f2286dc893080c010e0f6011ebe0ea3b7f809c56ee71b0a5e0eb068021c143e7e5d9a57478592b6246490b966f50618a913707ba3567a481c300429802d0c71c1e9646426266b32d544099c6c30689c3e439ca423d3be9da991a74d39e68e2c235581f1cd250ee729fa1f09f236c49dab973c9b2f801b8f0f8615d3e0bc2310484c060d47536693730f9a2d047a037212b0dde70ecc3a8c400058353acc73dc437002c1a1a9607bc29c1496a7a53ce694e59249044537499eb1bba718e6d4d44eee8d7003bc904e5385d8ecceec1e6500423d37c81d86cd216234e0034a6d8bdc40d207a7000bcb8b08d4e53f43e108d2763e9098006e3c46d893c23060d10535d7a6aa01c46f3471611aac0f8cf868571243bfd0f842349d8f8fe74c59098006e0c1a3c6e9a622d002c9fed31c2f655784d3450126b3002c3ddd324a88daa6786ce376382d334702a65833de2130b5885aac29d999fce528db4f3a4b69873133568e4d1c485846ab03e33e18574f82877fa1f09f3c2310484c52e621323349ae5cf208d276be006e0c1a3cb298280340f874bf38c8052f43af4bb9d985eca89))))) (b 2848 (b 2752 (b 2720 (p77Rp32 9 2688 32 0x7645d04b3251e5a6853606eb8610b3d0524a5f09ef3357f5b050eb7dc4df6e39b87dadb8 0xab2895232c8bbb335353c2350790149b3a81f62410981f0102548488518adcb8602ffb18046a17f9d065259e3d7988c54c446953b8ea99d4b6a4f52192a9286376fc7944b2d7a9c9c548589042084428644463c56b535ae6241091264ea6eff9b84d98221ecb90acea6ac482104222c1ead3b9cb447a51f2e1796241082111758970c04d1ff63008d4741949688f5e54c6a5752562a60c22145782e08f2896a5e4c2030c48210422a909b578f3fe536687b2e6241082111552b0c0ab9b21819c175d053894602695296a3a0cade88e4b00867fa18993080c4a4b4479ab2a92434c48210422148e90c2c79c4a9f954705912013a81015590afa2548cb22faccd4d4f08d41e40526cea07d8a98c0f80812a424428cc4571921a12a3f04580fba0b38346a8e8aac235208e10180fba38342a0a644a4802cc4821044a07db3a7c1e50e547271d519b211c9f37484c003b5455482bf34f6c3c5eb06878460c1a203b9cd145a6234f1987f406e42561bb96a2e3c71c5413497572e795f1a5426c84727c24f4a743e2ce091c222c2ec2d213018ea11a41ebf0314e8aa215c4a66a385c7c24f9898e453a426173c8222c2ed7c00dc183478d4d0c7f3513261018162c754265d23192e18d960915b340a01808f9e1188129d059d4234dc8353ca86d444d2a0724d0dbc79c1cc30315c2e18db61f3c23105c26f740a01809d42345909fa87b720d4f18a8689a4b8f849e2c59341974ba5573c9b2f9d42dc78189c12b0dd875b260d33643f7a8588e4f9e1188129d340312a67a83ae85b106a78144c20500c30042cea11a73e28b1e3aa132e92ef2be3e127ce091e4260312a676c0c3c4b7a16459d4234c4cb459b2e974aae17795f1f093cf8b382476c3c1690980c7508d20f56999cba4b871614a5f4a743e7846208c587162213e7c59c1238445873906ba0500c055051671fbd20285f0a39b21e0c75404f9e118805b40a01808312d0d6c41a9e4f3a8469699ad3fc7876423942994ae05f69e692b479852c3864c3020245c38b0a686cf253a1f3c23101f167048ed8782c835d02806027508d20f6b) (p77Rp32 9 2720 32 0x36060451a3e264ee74408bcbe7113115ca372f8dc4e56b9088e8f5378947a3a072f98c74 0x9c29fabcfe18010a0a5599a800ba7c5039b72eb80ee136a2dfb21519f093ce2aeeb1575ab8a709ece824c2030392956fceae43d97551f09bcbeade161921a43d970b4038ff7080cc0b088b0e72e1308070c010e0f435daa5aae685a2844585ab3898406070792b0050d96d32b709bb1cae43d97551f08b0b9c281c214ab6c27ead64c2030395d9c6c41488a2c004a4d32b709bb1c4e6c8d7611398bdb6aa632fab38b6e10403a8cabaacb5470ea3a26b751a9200b0d6625d56138aafa0a6ab238a075408d20480fc306492a8d800a3b555d7b2faa39c000a0be45d55d751d56eaa63888123a8d666a82c282f518cbc583f5faa6b896aa6109f9541ebee3282aaa959aa3bd84e2aa755192ca685d535c4a9f934aa584442f70809840615201890435454139832546c02384af52c0f2d70ea92031e6a8eb894e82cea32f28656901aa3a17ea9f549dc20c2685985535c4a9f934aa593080c2a40012f547712a7e553f0c00aa0a2ce3f2b1faa3800743aa55277080006deea8ea0b2e0017c82c04e825d54394968846a0f5e3120841088d2a82c953d924ea3a2b77fdd4ac605fe4468a480d4741949688f5e312084113a98c754eea7f2d704a95846a5484a)) (b 2784 (p77Rp32 9 2752 32 0x59329e27c169a620251a862f63511acc7a6d37b3a461d0d2acb21030841be18831607a4f 0x3d85ec6f6508382c7afc42cc0312863aded4154900010d171c0d554984061092b2f61382c7af8df4222172d7fc30004ecb50535b900a076adbd6d5a175ad083b9ca56ce216f970bcc07e186e102d1037f004c8d65d0f7559481c2eaa697c1801a56c44b2b6cca72c90702303984299c57b1a1398d8f2a271ba93080c56c6a0a3731918e046ef569ca1b897435eb5e110000c6fb2d7000f792ead68b000b9596076dd6a54900ec270b15a75eb068ab3ee102709f44da7c14d417890936f2b1f59d76ad2d721ecbaa8e006959b2afc3096892eaa3dc000b80b959e0eb462db4eacf801a4a568613f7958baced721ecbaa8e85c25d547b84e001aada2992610184eacffe180100174293080c1c559eb90f65d547002ee05b22db4e13d9d049840607252adf9d5c87b2eaa3e11a55e54acccc4c5d2991acb9c2709e4497595ac99f093cec3567dc20ac7d5e6b175c87b2eaa3803371a0fc39b5b80a6262cf175d5e4baa8f587bc3e1279c559c4b200587c48d64400c8e3eb1f486722770620a3c51a9d58d3b9ca003b134d855899898bcce2ace24b16ed61eb0357b4e14fd5e452b90f65d547004ef5ae0e6262cf178d615e9a85d3b09c559eb069cd9112cd606af357bae43d97551c00b16c783e5b4e0f773aa07cf879898b9c5ca00582d2f57f3b9ca2755f4007) (b 2816 (p77Rp32 9 2784 32 0xa3a011ab01699c933c629bc6b0f8c3d579005b9fa561a98af4be540cb19e0c05cad08d3f 0x3b89be4e70e022236460ce63a208eafeca85abf5fb6c4c1142021526dbc04823a216498423507abd704e308ae685001b53c4a01809d9bcc746cd908ae685001b53c4a01809d9bcc755f93a13ebee4d708ae6f713742800da9e2500c04ecde63a4642720f905876fa54142d08015f314a0666a2e54cc8e3b0812d0f58d11b2a557af7c9b6f208e2cb1809117a1049a9b540711164b44221d2ccd55ed1e2412180204af5c16c5e84126a48306d501c040844592d1081e84488ea0957ad5b7b08ae385070b42000a503335190593b19d95f84b7f2a1c4b3b4053505ebc082c018d58348af429c466a44dd1a173af38a5033353b3702aa958fae925ac4af29d84b870ab8387081c580f68b006e1063560d69023b3335423d3853a38ec46b2a546c0868c12bc35c93524af1f23d6f7a090063560d05cd9ac7950e2a3605e83464928095d73ded74963560d05ccd938c5c28400243c5280e2bbfec8cd81e9cbce62e8d84aebd744731ab06b4811d99e8f4b8a99c222be90f843abbb0e5776bb6088610b88b21d1a3df088b0bb020b3a8e5abaa2908641451fb5d91c19ba44c222c2ecea30e79c850a18e6a7573b7f8254cc8e3b0817f0443085c5aa67160b129972a99d1ef4dbc5338cf42002baa95332096ee782324e3b0938861ae98e63560d69023b3d5054e2a52e1a09f0cec29a33919b846902574c721001d92b81088b28b42000a5033351570611165380b0c2000a11d8df829a53bd71750e2b8e8504295c302768b29c7628c9822d35cb4e296817c80e48c08128f505bfa6ab8604ed16538ec519305725e4e161145f00c6c3c5b6e412723d6f7a09013b459752b8f050e52a4856694eb5c5ce874a1410a570c09da2ca71d8a32608b48b25344a7ce0e48c086a410a570c09da2ca71d8a32608b4a5e1cdaa03a7121efc3fb5d1a32114585b98625a1a695bfad99d86b775ab92ab484442eac7545413807e1832546e037081d) (p77Rp32 10 2816 32 0x3ed6355428768d51b86b2f4305c0b9408306106925019634872ed100a8fb2f0a423c74840bd1341a 0xa6a0bd226e8d0f6d78462a543871f04af4ac00631b587636b63dac1a0b9bb2f6dd6a471384fa26da8ea9201705344a2ed5cf6df20034acd95589c124ac76b562586bd7a6bc38d5834173c48a6f0a9a7c61134cc47dc096bb1cd89ec6224f0a68946704a65408016375ab12c35ebd35e1c6ac1a0b9e23f7d953800093ac6b6339e8a0b5b67627b18ce094c2a69f1844d3311eeec5f3133579f093c29a2512a0400e04b5ad58971ab0682e788ec38a48162b86bd7a6bc35cfe2a93e12785344a2540800b562586bd7a6bc38d5834173c476536dc2349ff2ec821624c8dc37ecac65d7840e17000a560d69023b19b6a2f9b16ad62093f812d7382532a70b128063560d05cd2bf4a9c278005bde6262cf2c6dacf5e0e0beec53595923eb13ba4d6b1049ea481c096b9c129950258961af5e9af08063560d05ce39898b3e1af62392176840e3a4ebc2018d5835a408ec58960e24f70ea920590c247152584aa5409625c6ac1a0b9c35ebd35e100e04b5bb3327950938000b22f5b945ca21f6159ebf6211afa43c6ba103961faf4b33540578648031ab207a73116423978d3a374811dabcf61db0dc9eca11a4ec381894b8a1840010ab26ebba346b6101897afe93b0e281d501000ef0f3815c18f9a3104f8aa69ad69f464a7051b32b2d0862a63abd866bd2382c84018d588871a746e902579e02bae7bd36a0666a769f186c21095b7000457ce233452b06ab9a6e5892278a1ae6d5161508d41ec852400e0204b089157ad3b09ade42a03ee5d38ec11e02a8508284c2030cb108d41ec852400e0204b089157adbb770a841412c0f04f08874a60306622d256509173501db8415ed1e24b078c010257aebe2cf8736a80e020438ece1c84e4a6495b424acd83448f2bd6965a950f6c2b582d783ac1a00810588ac0f40ccd49601c75a9610e4f1ec8280602041672cd824ed4b7268f64140301020b42063560c9cb1d605950b5ee79abe4e1b01f713a5b1304596bde411ec02744458f81019689505260357fd99a9603db5c3160cc45aaf8e6711b54070157d4789840601383a9fb59cfb47bb0e0204b00911b2306731d1016481c23507abd6a79b91bcc4d0a2115cd1b655102)))) (b 2912 (b 2880 (p77Rp32 9 2848 32 0xc72ce6e7235119d254289138f10c5181641290994d56c47ba4a4a8ac9f4eaa6af229b01a 0x3dc9724bb85cb33576212566cfb35001167b82c9d945acdb6794ce80dc875205d6cd673586f690980cc478acae39d8c01fa7b1809116268445a492ccbc8f5bde95f1160039afb0925667836b33559ce09e109966b0bae87406e4a01808e6b0dec76dcc0dfa0e43311e2b2b8e7637e7acef6751c1ec83413caad9c00050bafaaeccaac2a00bd60d0913842a4895584458026a007daf1e884585400514900e2ce3661746d734c8e3b0966df03b784b43d6af9e115cbb37d855d46283d674784572ec2bb0ea31f13c22b8f61116001b6159df295959b9224ac2961c32610b328b4d220602cd306d42f8f56cc704f479830f4c20602ea835d01ce80dc87524356457c78ec79d84fd5ec2b3be4192b366559a844496ccecc76dcce226101882cb7321822ac58e6a6c2800dcc2b50d1330c55c24b854ced2f420a0499241828060248aa7dec892b0b9ec424acd9966a0022b8f0596e6430455800a0b4d24c222d2e00076dcc3ad89138a61049661746c594c8e3b096111600f03b784b43d684ad83ebef6519084000a2566cbb65b80b2cee1063560d69023b593ec8e38861b11d78532d809cc6191840938435c02b06ab9a5554c65e102cea370c6ac1aae595a2dcc221af653443c0245f6159ebf6210b8807522af1ab06b4811d9092b365738b2ad91c710c389623af0d331478c4074bf8b259d6c4a9ab06a2caec821623a56ceaf03f19984383a7ce6272580b29a12566ca38d583516576410b12b9a845735c0031a70e4246b2115c97938584eb6e0ea374ea53a46d4f0eae247e53454518b6104964db25fc6e10723d096f3d0dc0e2c9286b0f6ba34e63c47c5c60c0c6d6b06ab9b61d368745b98438435de9a18900c6ac1aae6998c36f0870a600ac1a8b2bb208588cd06ae115c94ac863561e4e1617a68625c36e0ea33ac8a2695ac45c2e5d68e05590cf849f3825314800a68944a812c4a7730b09d0d2ac7f5e9af08063560d05ce1c6599a0ac215249d462958351610416763aef2a1cb20ba4c1129d1d46b56253b985845abc38d5834173c42c5681d502) (p77Rp32 10 2880 32 0x164342788e540372cc885349a24451635023ac4a37c3a0ae00094370adc41a5d543cc82942211d4a 0xdaa08ca541d48e0e4016856dca07c1f370254407a1083636d66b08b9a8280602dc2072b46a1b23067310120ca81f21d48e088e474016884e14193080c490d0a11a4c1b1b6b5125ac42eb59ac22e77082b973c8a9c18a983000daa0a01809cad1b2ebfa03551e8405b08b9dc20b428d6422b97c46d501d48e0ea3b416b57a570e8b338ecb0cf422b9b615b57c2005a196de603017f1e78459bed5b615d0af0bb35bad5648f5661b548b3a36b966471d843cb40ea4751da9c51fc4b43520285f5b88445846070785b39c7f66b3bc0f136a74649c7670e5e3418911ae6b4421b7665491384b0a805a9c7994d7544e27cb85c341747d84d783ac1a2912b6757746da96d3fd465e08c99c4878b0cf422b9afd61500964599c76103072d76466f94b75b51b1530418525855d1b5cd16b50991c7402d1b5e10c485c20a31329139addc29782da603148287c91316b50ae1779155a36bc361584005f3d08ae6d8561002d07a612cb4e8d06b863d3088b0e7680e07525a6eae6842ce3fb35cb0f2b4be500c04382c35a6570bb084ddb6810b84e9a4fed2e8910ae9f0452a696954e140b30cf520533aba4868703f860b974408cfe6526c90d457ce243dfad2710112965ea7a870c010e0f53ff031db41f2281dcb98569f01f85809a5cc8a0966ebd60d025ec7359a80f01edc35cd1e9bb0ad68fb45d9cc7b2110593b28a59ae4260306ba03721d481758600430da06b2b9a7637e76b46d9ec2f637b2841c163d7f49d810accf271aaf62125652a612d0e6b144912b76653928c1c5a2c9370593b2da066a02ce704f08479d9ae182ea835e80dcd65734ec7a0500c0400fc295da24fa614d41785fc7ae49b08ae59c952b7d01b90ea47012b43c84c063a846a6a019b39088afeb1ef4d8e6a09249ec424ac9dbe4260306803c1d94915b42b38c22b9694e8735f670dab6c5a0dd46e07ca74eba07e684572e0a6ea3141a5b841c952b701673b35c164eca2c01d884959b3ca6484c060d7406e43a92b2b8e17512b3fc31d8dfa0)) (b 2944 (p77Rp32 10 2912 32 0xb095241256b8d121506218ac21a0123c72789c30a88e1c4cf17871888d6179151f87e4a9200c09b 0x211edaf6cf0e4295715be41f3611666a0036a80ea472b409f21cab8adf2ccd5611160036a80ea472b409f185126b24656c6dad4baa8e557d88b5516c7b59c6d4f0eae1d483ce58566bf6b7bdadc71cb7adbcc8fe7f7b6d880efd7932c01ad66b08b9dc20b5be74f11be3ade275846d6ebb5d8e17551ca87afb116aa03a91cacd6256e968ae09e99896b7eae0b65ad5b1c8be5486b700036a828060272b46abb54075239587636adf51cb59e11e59acdee2cb965530a9ee16b73a00cce2367cb68cf5e5bbcb2ddab550500c04e568d126f6460ce62025ea903e43a91c1c8e802d0fb01f711cc8e2500c04e074006c8d6b741e90395a351d918339880902540f90ea470723a00b43edce3b51dbdacedb33132ca9d6166711b211edae20696e39b2daecbaa8e543d7d0091b4cc4b5b9f0c2ba7c1d0ceb6a830e5b4dae76b95aa80ea4b3589393e2263d68445943a91c279c942dca0169987533a3fa508ae687523839005a661d4ce8cf776e14b4db757ac2b2ed7d8884f9ff4766556db96bdacc42db33132caa6620f1d6166711b211edaf6b7b6aad54075259ac48901872da6d73727c44bb84889436a3b5261018b6a955b666265953a77d9d267b338908f6d77c1e44b59ac22e77082dbe91b4cc45ab63835adf4070daa03a91cacd764f5cf0e2709de8ed422b9ae16b300436fc21cdcad13166ffb4cc45a50cce236a828a472b437bf08d226104ce618061c1eb59c6d4f358eb08d91881cacd79cbd974ce6707200b4cc3a99d15b2306101a44a93399c1c8e802d0d8f63bb48d888c7723bf8eb67f7165f33897ac2d66b08b9dc20b5b9d611b6737fd3019f2da33d6bd4dda1eea8f7d2e9bcb5d8e4ebd9d6543cc988b5501d48e566b12242cdad9f6b798991dcabb88eae08874b56c70036a828060272b46db355b2a99cce0e40169987533a2b82d96479265cc4c99e847b64b8221d001b75413ca933116aa0a1cad8e0c056b7b46b7b230673105a07a4a83a91c2d66e47476c8c19cc404cd28060270723a00b469d385064c20312434284676c6dad4bad66b18091372ae5cf22a70fc30b6281005a37d84ad6efc63b61b2224d648cad8db5a97795f5acd630122613b70b53c13ca930180802d1bec2418e5b06d7e2458246d08ae4d014030138223e39005a37d84830691) (b 2976 (p77Rp32 10 2944 32 0xb8da888121f4a20e0e95ac804411f3b8d47d06a5dc1206873179b79e0512c4800481a358293784d 0x16878dc18c82f81264af3ba342e6b5501d48e5681b9ddcc6dfa985b2b7d8b33352beedf940fc6d4f24bed79b98931cf677396bbdcdc9824c38eb97dc8cd91ae6b6fd9098e0ea248955be6c23d01b90ea4766f31d0005be49373320b40a616cadf62cccd4e596b483944bf261845735c0e800d91881cad0d9ebc22ddb2c8ba54e17230036460ce63a2072b446d6f5e90c666a163d91f72898b6f59e237c75cbca9c0e96ad8e006d50500c04e568db8aafdc5db310daccbb27414d2a8852cfaa7c12cb96ad0906153e40aa6f972bb7cdbc4a9bc4e0006d501d48e5697238b646202f3835bfdc1c8e802d108f71936ebdc9c30e9684829a5510a59f54f8254de2040036a788752395a32591d07a597296bb8bc674b4245e1435dc9c3029a5510a59f54f8254de2040036a788752395a32591d07adddd0c2a79d2d090534aa214b3ea9f04a9bc4e0006d501d48e568847b92af77c30a9e74b42414d2a8852cfaa7c12a6f138001b540752395a2bd1a85c873388d2e3ed7d5eb0680a59f54f824c98eb8cf7179db27213068f2ab7bb81d2d1f4c29a82f12b5fa0ec32c7e716b30036a80ea472b476b8abe2263d5844595c1c802d330ea674685dc7525b70f1cf8e873388d8a5a11a408ec156b35845cee105c6d10e802e133d10991acbc84c622d540752395a20ee69e7066a5402bd2e171706b679d001b2310395a19b2310182c12d66e47401685501d48e9f3388d2e277079b2c01f0c2ba7c12eaa3df345aff40d2254e17038eb7fb5cd23699896b73a5ab63801b54140301395a35f112b801b6ddc46e1f70b1de8ed7338ae133d10993acbb5f4d2254e074001adb59ac22e770802567d73ea9b1f0c2ba7c1d0477d0cda2d7e4c20317038eb7fbe35cd112369988b5505004e568db63835adfbdaa2d044a541d48e0e44d87636a709b86b79422b9ae0896b33c36a80ea472b4476a80ea472b0ec6d436a896b3003cb4365a419e94e0ae0ad891d8845736492e07bb00cc3a99d140308011b2310395a3559da14a0742f11b546ca19330776d95b59da9e09e540418600168d2cb80833e222d6a7827955b061837fc7) (p77Rp32 9 2976 4 0x9bac55323 0xb26f13bddd1a32966ba28c9c22b9ae0006cb08b9fc30b9fd8956aa03ae870d7ba0d26e10395a3d92845734c2e7f6255aba1b8435da800daa03a91cad1295c22b9ae10d7ba0801b230610395a3b36e7fcc748c824c555ac40c4b42eb5a115c7fc3018b11dcfee7b611165845cee10001b540752395a05d)))))))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 176 117 1616 7 1188=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zv zPay:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h27:(zb<=zi))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h32:(zs>=0))(h33:input51 za zb zi zk zm)(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h39:input52 zR za zb zk)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h61:input30 zP zR zg zh zi zm ztheta)(h62:input31 zP zd zg zg1)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h66:(((ze+zo)+(2*zyy))>=0))(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h70:input27 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h72:input35 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h75:input37 zP zd zf zy zyy zzd)(h76:input38 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h81:input43 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h84:input46 zP zR zd zg zg1 zl zo zphi)(h85:input53 zP zR zd zg zg1 zl zo zphi)(h86:input47 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h90:(((zx+zU)%2)=0))(h91:(((zg-zyy)-((zg-zyy)%2))<=zv))(h92:((((zg-zyy)-zZ)-(zx%2))<=zv))(h93:((((((zg-zyy)-zZ)+zY)-zx)-(zY%2))<=zv))(h94:(((zR-zT)%16)=0))(h95:(((zR-zT)-((zR-zT)%32))<=zPay))(h96:((zg1%2)=0))(h99:(((((((((((((4*zk)-zl)-(5*zs))+za)+zd)+(2*zo))-zz)+(16*zi))-(4*zb))+zP)-zR)+(2*(zv+(2*zyy))))>=0))(h100:(((((((((((((((83*zk)-(15*zl))-(93*zs))+(22*za))+(27*zd))+(13*zo))-(22*zz))+(299*zi))-(48*zb))+(48*zyy))+(5*zP))-(8*zR))+zT)+(24*zv))>=0))(h102:input64 zR za zb zd zi zk zl zo zs zv zyy zz)(h103:input68 zP zR za zb zd zi zk zl zs zv zyy zz)(h104:((((((((((((((25*zk)-(5*zl))-(28*zs))+(6*za))+(12*zd))-(6*zz))+(87*zi))-(9*zb))+(8*zyy))+(4*zP))-(2*zR))+(21*zH))+(4*zv))>=0))(h105:input65 zP zR za zb zd zi zk zl zs zv zyy zz)(h106:input66 zP zR za zb zd zi zk zl zo zs zv zyy zz)(h107:input67 zH zP zR za zb zd zi zk zl zo zs zv zyy zz)(h108:((((((((((((((((597*zk)-(107*zl))-(607*zs))+(159*za))+(307*zd))-(85*zo))-(159*zz))+(2076*zi))-(290*zb))+(38*zyy))+(99*zP))-(1*zR))+(45*zT))+(19*zv))+(20*zPay))>=0))
 :0<=((((((((((((((0+(8*zP))+(3*zPay))+((-2)*zR))+(6*zT))+(12*za))+((-34)*zb))+(24*zd))+(132*zi))+(30*zk))+(4*zo))+((-44)*zs))+(12*zv))+(24*zyy))+((-12)*zz)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zg-zyy)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=(zY/2)
 let zd30:ℤ:=((zR-zT)/16)
 let zd31:ℤ:=((zR-zT)/32)
 let zd32:ℤ:=(zg1/2)
 let zd33:ℤ:=(zzd/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 9 0 328 atI).symm clauses derDB thDB hot rpDB 176 117 1616 7 1188 cK (b 33 (b 16 (b 8 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (l zh)))) (b 12 (b 10 (b 9 (l zo) (l zy)) (b 11 (l ztheta) (l zg))) (b 14 (b 13 (l zk) (l zd2)) (b 15 (l zl) (l zm3))))) (b 24 (b 20 (b 18 (b 17 (l zf) (l zzd)) (b 19 (l zd) (l zQ))) (b 22 (b 21 (l zg1) (l zR)) (b 23 (l zm4) (l zpi)))) (b 28 (b 26 (b 25 (l zm5) (l zm6)) (b 27 (l zT) (l zs))) (b 30 (b 29 (l zm7) (l zm8)) (b 31 (l zb) (b 32 (l zm9) (l zm10))))))) (b 50 (b 41 (b 37 (b 35 (b 34 (l zd11) (l zH)) (b 36 (l zm12) (l zd13))) (b 39 (b 38 (l zyy) (l zx)) (b 40 (l zY) (l zU)))) (b 45 (b 43 (b 42 (l zZ) (l zd14)) (b 44 (l zd15) (l zexc))) (b 47 (b 46 (l zP) (l zd16)) (b 48 (l zm17) (b 49 (l zd18) (l zm19)))))) (b 58 (b 54 (b 52 (b 51 (l zd20) (l zd21)) (b 53 (l zm22) (l zm23))) (b 56 (b 55 (l zm24) (l zphi)) (b 57 (l zm25) (l zd26)))) (b 62 (b 60 (b 59 (l zd27) (l zv)) (b 61 (l zd28) (l zd29))) (b 64 (b 63 (l zd30) (l zd31)) (b 65 (l zPay) (b 66 (l zd32) (l zd33)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row120 h21
 ·exact row12 h69
 ·exact row117 h67
 ·exact row116 h79
 ·exact row118 h41
 ·exact row128 h88
 ·exact row1 zT zf zpi zzd
 ·exact row153 h33
 ·exact row114 h25
 ·exact row14 h68
 ·exact row111 h74
 ·exact row109 h72
 ·exact row124 zg zg1
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row126 h83
 ·exact row15 h49
 ·exact row17 za ze zi zm
 ·exact row16 za ze zi zm zo zyy
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row18 za ze zi zm
 ·exact row8 za ze zi zm ztheta
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row108 h71
 ·exact row115 h84
 ·exact row127 h76
 ·exact row159 h86
 ·exact row121 h75
 ·exact row123 h81
 ·exact row131 h87
 ·exact row112 h70
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row107 h89
 ·exact row129 h78
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row106 h30
 ·exact row6 za ze zh zi zm
 ·exact row7 za ze zh zi zm
 ·exact row19 h30
 ·exact row119 zh zi zm ztheta
 ·exact row5 zm ztheta
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row3 h73
 ·exact row4 h57
 ·exact row21 h51
 ·exact row125 h43
 ·exact row172 h85
 ·exact row154 h33
 ·exact row152 h39
 ·exact row24 h48
 ·exact row11 h52
 ·exact row9 h21
 ·exact row10 zm ztheta
 ·exact row13 h53
 ·exact row113 h30
 ·exact row110 h30
 ·exact row132 zphi
 ·exact row23 h50
 ·exact row130 h80
 ·change 0<=87*zi+((-6)*zz+(6*za+(25*zk+((-5)*zl+(12*zd+((-2)*zR+((-28)*zs+((-9)*zb+(21*zH+(8*zyy+(4*zP+(4*zv))))))))))))\/False
  clear*-h104
  omega
 ·exact row29 zT zf zpi zzd
 ·exact row37 h4
 ·exact row58 za ze zi zm ztheta
 ·exact row57 h40
 ·exact row141 za ze zi zm
 ·exact row195 h106
 ·exact row30 h23
 ·exact row207 h103
 ·change 0<=299*zi+((-22)*zz+(22*za+(13*zo+(83*zk+((-15)*zl+(27*zd+((-8)*zR+(zT+((-93)*zs+((-48)*zb+(48*zyy+(5*zP+(24*zv)))))))))))))\/False
  clear*-h100
  omega
 ·exact row55 h22
 ·exact row133 zg zg1
 ·exact row144 zh zi zm ztheta
 ·exact row145 h61
 ·exact row33 h13
 ·exact row137 zphi
 ·exact row28 zT zf zpi zzd
 ·exact row85 h32
 ·exact row193 zh
 ·exact row32 za ze zi zm ztheta
 ·exact row189 zg zyy
 ·exact row168 zg zg1
 ·exact row167 h62
 ·exact row202 h105
 ·exact row26 za ze zi zm zo zyy
 ·exact row140 za
 ·exact row27 za ze zi zm
 ·exact row66 za ze zi zm zo zyy
 ·exact row63 za ze zi zm
 ·exact row65 za ze zi zm
 ·exact row31 za ze zi zm ztheta
 ·exact row178 zx
 ·exact row203 h92
 ·exact row48 h24
 ·exact row103 h65
 ·exact row205 zU zx
 ·exact row206 h90
 ·exact row169 zh zi zm ztheta
 ·exact row67 za ze zi
 ·exact row64 za ze zi
 ·exact row40 h11
 ·exact row150 h63
 ·exact row166 h66
 ·exact row80 h18
 ·exact row49 h23
 ·exact row50 h38
 ·exact row41 za ze zh zi zm
 ·exact row79 h15
 ·exact row139 h77
 ·exact row147 h42
 ·change 0<=16*zi+((-1)*zz+(za+(2*zo+(4*zk+((-1)*zl+(zd+((-1)*zR+((-5)*zs+((-4)*zb+(4*zyy+(zP+(2*zv))))))))))))\/False
  clear*-h99
  omega
 ·exact row199 h102
 ·exact row87 h47
 ·exact row86 h45
 ·exact row45 h9
 ·exact row46 zm ztheta
 ·exact row38 zm
 ·exact row39 zm ztheta
 ·exact row43 za ze zh zi zm
 ·exact row42 za ze zh zi zm
 ·exact row78 h8
 ·exact row44 za ze zh zi zm
 ·exact row77 h7
 ·exact row135 zh zi zm ztheta
 ·exact row47 h8
 ·exact row36 zm ztheta
 ·exact row52 h20
 ·exact row74 h29
 ·exact row81 h19
 ·exact row56 h20
 ·change 0<=zg1+((-2)*zd32)\/False
  clear * -
  omega
 ·exact row136 h16
 ·change 0<=(-1)*zg1+(2*zd32)\/False
  clear*-h96
  omega
 ·exact row88 h14
 ·exact row70 h0
 ·exact row84 h28
 ·change 0<=2076*zi+((-159)*zz+(159*za+((-85)*zo+(597*zk+((-107)*zl+(307*zd+((-1)*zR+(45*zT+((-607)*zs+((-290)*zb+(38*zyy+(99*zP+(19*zv+(20*zPay))))))))))))))\/False
  clear*-h108
  omega
 ·exact row71 h45
 ·exact row75 h46
 ·exact row134 h36
 ·exact row91 h2
 ·exact row54 h9
 ·exact row53 zm ztheta
 ·exact row83 h26
 ·exact row59 h46
 ·exact row183 zg zyy
 ·exact row201 h91
 ·exact row212 zR zT
 ·change 0<=31+((-1)*zR+(zT+(32*zd31)))\/False
  clear * -
  omega
 ·exact row95 h10
 ·exact row96 zm
 ·exact row97 h12
 ·exact row146 h35
 ·exact row92 h4
 ·exact row61 h19
 ·exact row148 h17
 ·exact row51 h3
 ·exact row158 h27
 ·exact row68 h1
 ·exact row94 h34
 ·exact row98 h44
 ·exact row69 h37
 ·exact row99 h44
 ·exact row72 h47
 ·exact row196 zR zT
 ·exact row90 za
 ·exact row93 h6
 ·exact row151 h77
 ·exact row182 zY
 ·exact row198 h93
 ·change 0<=(-1)*zR+(zT+(16*zd30))\/False
  clear*-h94
  omega
 ·change 0<=(-32)*zd31+(zPay)\/False
  clear*-h95
  omega
 ·exact row200 h107
 ·change 0<=(-1)+((-132)*zi+(12*zz+((-12)*za+((-4)*zo+((-30)*zk+((-24)*zd+(2*zR+((-6)*zT+(44*zs+(34*zb+((-24)*zyy+((-8)*zP+((-12)*zv+((-3)*zPay))))))))))))))\/False
  clear*-bad
  omega
 ·exact row138 h58
 ·exact row149 h59
 ·exact row194 zh
end Mixed76gL
namespace Extra76f4
private def atI :ℕ:=0x190dd5ba3736e4dc5b836f12824d5507e0ec1d43a0720c61882e85c0b616870053264148288501b81382684c2624c02404708c1106b043084100970330620c01782d0580ac0f81e0340640c0150280440800f01c030058051a400c00800
private def atoms:At:=p77Pick p77GAt 11 7 0 68 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 7 0 68 atI
private def clauses:DB:=(b 47 (b 43 (b 41 (p77PickU 8 6 0 41 0x305012242a0c0e16186e72344e20104c5c62787a141e7c7e060822006870800204320a6a6c82845e60) (b 42 (l 0x1683602) (l 0x1d87402))) (b 45 (b 44 (l 0x420f80303) (l 0xdc3902)) (b 46 (l 0x701a02) (l 0x4a120461100b05)))) (b 50 (b 48 (l 0x400f80303) (b 49 (l 0xf03702) (l 0xa02602))) (b 52 (b 51 (l 0xb82c02) (l 0x1986402)) (b 53 (l 0x5815854148461104907) (l 0xe83602)))))
private def derDB :DB:=let p:=p77Cl32 8 255;(b 86 (p 54 32 0x48a098b45609bb0d5018d86cd02a9840db845605a4a0e1bcbe02c960ba382e7e0b8d5a09c968820b84a3894a0aba40ac4187f94808c2a22253100a1998a517ac32df1d0107f64a84b99f20cc91f8900de9014479641fa4629890fb709fb008a898b9e80a4352bc37984e3898a758427852d2141244c151181284c7f798cb52147bc90fe58c60c73a2d41199e8217838ac0d1a16f898c8085f24bda867d9060852d691fe7909c9505ecb7d444041a5271c4723682188c6728386e) (p 86 4 0x25135b155c02ce02a))
private def mkDB:DB:=b 54 (p77MapMask clauses) derDB
private def thDB:DB:=(p77Rp32 8 54 21 0x293b1d1b158aa61d120d0108101001011601010109 0x2018180000992784034002481a06a0a0900c001266f893cf38298a18a00803a2082a6992488082642850801208810860009e041888a468c882040001d50e4004f1e0b008c2ff048002330004102)
private def hot:DB:=p77PickHot 7 4 0 16 0x8f017aca94e6c172cd72d98ad4b7
private def rpDB:DB:=(p77Rp32 7 75 15 0x115d728ac0baf3038b2530b1492 0xd6b152a93b20615e4e2ad270b508e1139e4ac15b6a295469fd10ca4ec808d956c48c28ae22402fc634a34fe01a14ca14580c69fd186890203a10769ec2877708c22c21f81e04713c90c37511552ee17e882)
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 54 41 21 4 15=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zv:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h19:(zo=((2*zd)+zf)))(h23:input6 za ze zh zi zm zpi)(h27:(zb<=zi))(h28:(zg>=0))(h30:input9 ze zf zg zg1 zy)(h33:input51 za zb zi zk zm)(h34:(zH>=0))(h35:((zH+zi)<=1))(h38:input11 zR ze zpi)(h39:input52 zR za zb zk)(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h48:input17 zY zx)(h58:(zg=zg1))(h59:(zy=zf))(h60:(zl<=((2*zs)-zo)))(h63:(zyy=zzd))(h64:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-zz)+(50*zi))-(2*zb))>=0))(h74:input28 ze zf zg1 zzd)(h76:(((((zx+(2*zR))-((zx+(2*zR))%2))-zY)-(2*zR))<=zv))(h77:((-(((zY-(zg-zyy))+(2*zR))%2))<=zv))(h78:(((((zk-zl)+(5*zi))+zyy)+zv)>=0))(h79:((((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*zz))+(5*zi))+(1*zv))>=0))
 :0<=(((((0+(1*zk))+((-1)*zl))+(5*zi))+((-1)*zb))+(1*zv)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=(zo/2)
 let zd17:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm18:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm19:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm20:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zd21:ℤ:=((zg-zyy)/2)
 let zd22:ℤ:=((zx+(2*zR))/2)
 let zd23:ℤ:=(((zY-(zg-zyy))+(2*zR))/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 7 0 68 atI).symm clauses derDB thDB hot rpDB 54 41 21 4 15 cK (b 27 (b 13 (b 6 (b 3 (b 1 (l ze) (b 2 (l zi) (l zz))) (b 4 (l za) (b 5 (l zd0) (l zm)))) (b 9 (b 7 (l zd1) (b 8 (l zh) (l zo))) (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (l zk))))) (b 20 (b 16 (b 14 (l zd2) (b 15 (l zl) (l zm3))) (b 18 (b 17 (l zf) (l zzd)) (b 19 (l zd) (l zQ)))) (b 23 (b 21 (l zg1) (b 22 (l zR) (l zm4))) (b 25 (b 24 (l zpi) (l zm5)) (b 26 (l zm6) (l zT)))))) (b 40 (b 33 (b 30 (b 28 (l zs) (b 29 (l zm7) (l zm8))) (b 31 (l zb) (b 32 (l zm9) (l zm10)))) (b 36 (b 34 (l zd11) (b 35 (l zH) (l zm12))) (b 38 (b 37 (l zd13) (l zyy)) (b 39 (l zx) (l zY))))) (b 47 (b 43 (b 41 (l zU) (b 42 (l zZ) (l zd14))) (b 45 (b 44 (l zd15) (l zexc)) (b 46 (l zd16) (l zd17)))) (b 50 (b 48 (l zm18) (b 49 (l zm19) (l zm20))) (b 52 (b 51 (l zd21) (l zd22)) (b 53 (l zv) (l zd23))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row152 h39
 ·exact row24 h48
 ·exact row7 za ze zh zi zm
 ·exact row6 za ze zh zi zm
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row106 h30
 ·exact row154 h33
 ·exact row5 zm ztheta
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row19 h30
 ·exact row3 h74
 ·exact row125 h43
 ·exact row49 h23
 ·exact row50 h38
 ·exact row54 h9
 ·exact row44 za ze zh zi zm
 ·exact row43 za ze zh zi zm
 ·exact row77 h7
 ·exact row78 h8
 ·exact row96 zm
 ·exact row97 h12
 ·exact row102 h60
 ·exact row210 h64
 ·exact row84 h28
 ·exact row146 h35
 ·exact row81 h19
 ·exact row45 h9
 ·exact row94 h34
 ·exact row98 h44
 ·exact row86 h45
 ·change 0<=1+((-2)*zR+((-1)*zx+(2*zd22)))\/False
  clear * -
  omega
 ·change 0<=2*zR+(zY+((-2)*zd22+(zv)))\/False
  clear*-h76
  omega
 ·exact row95 h10
 ·exact row33 h13
 ·change 0<=1+(zg+((-2)*zR+((-1)*zyy+((-1)*zY+(2*zd23)))))\/False
  clear * -
  omega
 ·change 0<=(-1)*zg+(2*zR+(zyy+(zY+(zv+((-2)*zd23)))))\/False
  clear*-h77
  omega
 ·exact row140 za
 ·exact row37 h4
 ·exact row61 h19
 ·exact row70 h0
 ·exact row89 h58
 ·exact row73 h63
 ·change 0<=5*zi+(zk+((-1)*zl+(zyy+(zv))))\/False
  clear*-h78
  omega
 ·exact row68 h1
 ·exact row51 h3
 ·exact row158 h27
 ·exact row93 h6
 ·exact row62 h59
 ·exact row101 h59
 ·change 0<=5*zi+((-1)*zz+(zo+(zk+((-1)*zl+((-2)*zd+(zv))))))\/False
  clear*-h79
  omega
 ·change 0<=(-1)+((-5)*zi+((-1)*zk+(zl+(zb+((-1)*zv)))))\/False
  clear*-bad
  omega
 ·exact row99 h44
 ·exact row71 h45
end Extra76f4
namespace Extra76f8
private def atI :ℕ:=_hU
private def atoms:At:=p77Pick p77GAt 11 9 0 257 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 9 0 257 atI
private def clauses:DB:=(b 138 (b 123 (b 115 (b 111 (b 109 (p77PickU 10 7 0 109 0xf229902390e65e97c6699c5f98e3d00c0505a0f910401123f908428481b8fc1a0701485c1885419066288a03e0ca60828200fa6a0ee128ac500c42a998080502f8245218a6a990078180993e5182e0681c08806100002c8b4601ac67812058320d83c1f802010b8308c8611a00200a040340e03a1f09e290bc3c0f65d978690c0319a2699ae0c196) (b 110 (l 0x5b16a02) (l 0x5c16e02))) (b 113 (b 112 (l 0x20c8502) (l 0x2208302)) (b 114 (l 0x358d402) (l 0x962480303)))) (b 119 (b 117 (b 116 (l 0x4a12602) (l 0x2c0ae02)) (b 118 (l 0x6218602) (l 0x4f13a02))) (b 121 (b 120 (l 0xb02a02) (l 0x1104202)) (b 122 (l 0x348d002) (l 0x9a2480303))))) (b 130 (b 126 (b 124 (l 0x3b08a02) (b 125 (l 0x2308a02) (l 0x6318802))) (b 128 (b 127 (l 0x4b12a02) (l 0x5a16602)) (b 129 (l 0x1384c02) (l 0x1184202)))) (b 134 (b 132 (b 131 (l 0x5114202) (l 0x982480303)) (b 133 (l 0x5314a02) (l 0x5515202))) (b 136 (b 135 (l 0x5896002) (l 0x388e002)) (b 137 (l 0x6519202) (l 0x22c8d02)))))) (b 153 (b 145 (b 141 (b 139 (l 0x5414e02) (b 140 (l 0x4c12e02) (l 0x2408b02))) (b 143 (b 142 (l 0x5695802) (l 0x4912202)) (b 144 (l 0x5795c02) (l 0x4e13602)))) (b 149 (b 147 (b 146 (l 0x368d802) (l 0x2e88202)) (b 148 (l 0x4811e02) (l 0x378dc02))) (b 151 (b 150 (l 0x4711a02) (l 0x338cc02)) (b 152 (l 0x2d88202) (l 0x1d07202))))) (b 160 (b 156 (b 154 (l 0x1805e02) (b 155 (l 0x1605602) (l 0x5d17202))) (b 158 (b 157 (l 0x1b06a02) (l 0x4190402)) (b 159 (l 0x4600e02) (l 0x4591402)))) (b 164 (b 162 (b 161 (l 0x4390c02) (l 0x1e87602)) (b 163 (l 0x942480303) (l 0x2188202))) (b 166 (b 165 (l 0x2388a02) (l 0x4d13202)) (b 167 (l 0x2108202) (l 0x1e07602)))))))
private def derDB :DB:=let p:=p77Cl32 10 1023;(b 616 (b 392 (b 264 (b 200 (p 168 32 0x101b3c336523fe1a1958c320bacd4370032001abc39672feae23147f7100484876f88a3f1e62b2a8d1c32080155e00235c0a13604198e1802676c813a947704108861b8d587866086ca97c3551291b87084a78121c9562c1c380fa4c43732dd86448cc22349b8460c9c0a13545852da0f0a0d62e119213088cd2e11955b0888898446b5708cd5ae11a9b5c2355b3846) (b 232 (p 200 32 0x1644f62182736a6606240232ab70dc044420dce4667868cbc29fc480183e921ca1e9458fa0b90a5655943aca1c3151bb864d203f10e00994ee1c2f008195054c024cc8c98040b58328720cafd80e0172363c34392d5e1a01cd9f0d00e66f8680404b30266428707e449102a45d1768b92df56923ce597c8a1922820925cfe8b0207f4261a4b1a02064403527692c86ea2092dbe6903fd66868b05b06e0d9dd122535602e4c7047168280e040c16cc1498076954f0d12438440cf271987008851209c1160160d9e198e256c1f8880895c95f913578c6085d76c8700a48939e06cf8c8) (p 232 32 0x7a0268831201893708c139b43501120f2cdd6a238ea059f872aa52fc340a9b864e201690e050654c3129e8dfc355235864ba950f86a63430c91b3844086576c87069be5e86a0aabdd0e02ab370dc0131fea05ae0c1fca9825302f88f78684b9b0cce120180cde19855a6a1b8851661b84dbc32490a8fc353d88d7c35501394bc6e63118dcc3253165c10ace338e54c141634580b96a90300c88d0))) (b 328 (b 296 (p 264 32 0x55b2a1e220b3258f8867a715ae219a5a8a878886c6103e9001a0c491526cb715ec555f110123730c8103b786df10c72fa307058b1601d9557c340534955f1101127c1305c11618ac4a39f88c0b11ac08089037c93882121884824bf88c8c12047f1218135e662384689f7f11425d784884beb2620bf9680e171f8188ec49f0b111cd06d0202241a4983a0c4808ba8982e08b00848287da82ba8d00cb0402c5890049e5535120f402d3062424d6004dc48011c1154abeb4790e09db14301890) (p 296 32 0x2df85827045859999fc34f8a8568a070e01981c020a671605d4a160b062c154fc320e688b0a411847c35139160043c30dc1c179f336a180a9f1843f3cc23395f2d4553c444c8237f07789fc92d863d81fc2fe48f2899201a20693e24822219972441dc5a000a3247f8135c7000303006e9c2c011c8a112e0700183f549ff536fc840481af585c620d4035f33f96fc63042062f3f97cfbc285027cc96e0883aff878287228a8698a1135f827b029a4a8f8880e5a2a3e220a878e8d38a408cab70cc143a7c6d710c1157e1401c31602e9abac5142c233014bf1505c7e092dc68b5d062865dac9cc195fa1010b07b015325c129381272e0568ee0cf26165821c144a3024cc98e)) (b 360 (p 328 32 0xc0e981eb04673d5838ce49fe3308149cfe34fc64040bb98882e28d0c3127ff8d2f19050c6f96107343a006b70a343913dc1dc553009470f1a003e28699e3305058171c2db468422f81178860d47afd831d8caf67c2880d2dc8ee3cfe64c4f7401c287c3bf96a0c24f921c8860c507291b808b008007eb239160188302f0b7f16061401c15022c1a11e5a108fbf1b451f85634bc47fa2a08244647990634783ae646811a3c29b83053704aaff91361583bb2591c944d63c05442bf263382d82812d38c024e438253fea843462b0ce742c1228584d1a3f040f8a81b78ecd7566633a0cccb81a0c58750b5790ade3382adfb893f6a2a082891653eb0a60530d10ce608408984e08b0) (p 360 32 0x21a7c0f68d44127e12f473396903a4ba9061e8810214084e80c99ee084b5084612fe651a7ed3eca5f9caa8f23587791abe05ac734115f8a0a8de3960be8f222c68ab9238c50a3fde93026e1ffd827eea49fa9f5187ffa2bb276aa230e95800445ff18c526ff0cc606e23fd8018d9f236c89917f31410dde30a7f9147fc43e0bc0f3f49ea38c63f8441faf628650824fe628a10c42197c47167f91bc610fd0c1204ffec6159575076108cbbfa4bff8ea081924c281338d180213f8326638217cfb1614789e204494e79466cfe6f1543db0f0a014b8040c014cb0c96041142e190c660618d1f4c6810a5c292e08d3e6cd810b7c770e88fa6b428ae0fd260dfc972338a09cd1608e1f000218a3f8628bc9a715786aeebb03447d35a14570603a030c5811c101048ad419ae085e8f0054241a2834e0428335c102d41f909380180704283360c99ee2bc8477c8d20be11d410b94a113ff001420c88129c101ded1927f687bf28bc38fc2329ea08aba848881e18d008c5e8780869ac18f0)))) (b 488 (b 424 (p 392 32 0x32c15c9d43dcaffef0cb604781460f1c3022c1892a3508d067b82c40a10b1cb89121c18369c81812283eae6181863418a0208202968489ce1b8894fe07f99ca873e3ff96809180b802069fbf8f008c86ff615fef64881ffa66c880d7899210adec21708658249fe1107cf08aff82b8249eca96062fcc70264081420c78335c1435df80001c0b5020419731cd25817c83fc8df597fca32c4040d832511d81167e437c2000c40ded2d29aa1889b883fe46f993e42030bb8440c61a7c089c60c7704c8101205cb5a045ab260489139c3062c0ad0b24589ce1c6df0a6b8232ffa270841bfc3d08cb505f26ff0001f715721811130a7c7ffd14fcb905ef2d0f123ec2a3bf097a3a868c1d20022402108c29f8fff6bc93f84ab898a3b58e197170c203586253820862aa9d7d9a4880175107101f828b028c1d200224021d60fac9a00a9f83a8a5b03729c20ffda517fe2434232c7f13d4331ddd820c740a52139996e0c356241b1027c2811a022017673827ca090bf9a12c09a98a28e688ffea2a2c) (b 456 (p 424 32 0x64fca9d056419321c5944fff04000913f44083048119ae0f428e50fe2002e7e01a1927dac9cc0c3b7a1c78860cb162e2182120835a3d79bc2dc194e1ab98bfe4ef8a808465c9c88f804697c954435fbda1111a369068f95370830308c33faaa083938da20001c6150c9300b22215924e3ec13e718a1296b2b03ff5c072fa423354119c627fc313a7c20bffb0f4a7a8bc5a2efc8f7e7aa4a0640ab241c02148465a9cbf190a098fa047820c3c1a9424a6193a14f7044610fe1b8bbfa00e7d96a0b0482882b9239fe5002920def824ee12049a1aec0b1b936f27282c6a1024fe386ca2832a595ffa26828821ee08638201c2ceca4caa7790afe10d7f5280c12095f184f528c315541b8d6000a7f18fe9c846710a5f19ea088d18ba280800a1788930184e3bc477f9c7f1d41d350e7c7ff76153cc2ff32d0b508fec430412ed4c18c660550cacfc8108145f77298531edc820a30083420cec30a2800f060c9a6e09d8931e6f78a8082ed1ddb51853f12fe528ca189571c8469a8ca0ffc6d2bca) (p 456 32 0x10bb371f06338204481033508fc62c1932dc138fd08c1612103000a871a0101010bae424c2a170326010a4a56fc6bf84697802af8726a826c153febca13fc61217e52d5198340a605040df1a304511eb419ee582117cc3fe0408f06245d17a63821822018ce2ee18b9fd40a251fe29ec3df38ae8e2961de0938a62ae18210058a3ff21aec02004433cb0b513d220101005f194d01cf2d19260103441b259f210b513b26012e19416d31010fa30526011470eff4b15306b2c89fc335819b21103f157a0313220108ca4ffca400561e2c28f85634bc2dfe54554bbf5ec3e5600200d1c11eff0770d1604ec11a541a9ae140813827d03267ba370048e5cc47234170242021246e004b22e4c023891f85e001008bf50518338eda0c2f190092a15d79e90e1dc8124c68099828f008abc8de588608668448479f88ebf8ba8a6302021046ab1802063c0211972711fe1400a5b44020d7e924be928a3afb8a5e026a08f9bab850a833e33f857f6aaa021a048479f78fbfee194c0ce2a62ba1b288640028a2ae71809298b5825864b7db8c))) (b 552 (b 520 (p 488 32 0x2a4c05631b7e148c30f9823685f17906af8e6ba920202175d1e54363c0e167b9d121e2320261f3416e717a31837448788880ea08258f7f8208b45829e0125f9cd8875eae13f8dff88e11f8f110c0ffe28a020f3ad2a0cf73101497059811214cfd1a4c69d0416832100c0a2e097fc88445e0bfa31604ce417e0ff253304215f6239fca621c262fcc525105c8fec431cd817fe96944237de5cfc2331439410c104c1fd78c86064c1c162c48042158d7f13035fdc2198d70d046979427fd46baba9a020bb6462c03a028830f619228b400096f105a0407e0a8c8863bedfa5001005ca2107099fea831e3dff50421688268a982082d8fffca83120ca08610c2a60820ae1824102dff78a9b0ada12802bb2a80200c0106057853dc3066408106a4088d98408302d4e705301036c0811c3444f167419339c1c24211885f36c2ffb54038c662fd050da85037408e102c840520c88139c10c91455ac0413405051ffb0c13d810c77db5c115618a0032c9e05efe34581020c0c102041ed020528e007438b5a9c8a6e08208b5e66097fc43b2096c1ae19601fdd4496294c080b860d25a21d61920862ba892086c8a28c00b182192814f928c4c) (p 520 32 0xe48106173af00b80a4a0fc09ce0faa8acf688228718e7005822ae2844bc096192d83cb8c188f01052f0fbf1e0119553ffc540415c124d2790419540040894750fff14506f0d7644083028c8fc020400306c4385111949149c71c114b3fc19823432df0432529830433c3558111bd4b0240031a01288bfa9c2118aff9102b0e0c1e0c9f68ca559415a6048106c7c84040c3a1260c088e43d2705335ce0c3040614883521ca81bb050744815396feb605f3419e52f30c705fc0010f143f5a0ddc23f3774113c44c421fb5610116fe34fc700463142221ffdad0ac73494136257b01091bb105352601b9d40850c000830b1409ab4a419341c1022429996104b0269418901e818d0a8b82705845c5c38ba2ec9706a008043c41282a380c980479c564b14b0eb0c610315164f2531452c45fcb8550db65f4883f863bb98208e08639d502192aa20842063a62b6c0d012040000e8ae010284b70cd1b3925c4307090847788f3f78c63989c2d7f2607fe351430458d328ff8c660460f8b253eca10917f2049f29aa0810216a96dc7c190e0a88c8296888b46018093018208ab7c42fee8a43024618112040cd423f18b064409ce09309084778923f213e227cb504a12fc7d5c4615fc21afde7184a3994a1294625fda28046d2bea)) (b 584 (p 552 32 0x795ca826be0939da298c188bf8f7839dcb024dfb96c0a87800bc06f813a08e510218c3faa09af824e7994c0816e44884012e89110880830e0a20d069383ea23004880461c20a668a28a1821aa08dbfc2686cb3a1d8d610bfe716feb0aca5d878417d1564e27fde7584e7cb0e700fff09ea0df0d623fe58e00a5362004ae4aa4a693020c71867c608e20e9f86998c0832a0c58168090ad36fea89360c9a0e081ae10254103c1890264500bad42a0e0d1b9cc1f990bf86092c09250fca1402a000706045c56e04f7045f99ef42851efc0bb29c509a1f1000f3f76308aff097a7a830dbd30e1a9391dc108000f1e923ff0c860411770631dfb4359226e28110ffd4349810296110be059c45fd725087e1a115f41410034dd049600ac794b24d2c51434c38c3ffc96c31c10c57581eac25fcce30b7f349421dfc0e2840c084651e4270cf2f28629f9b88800bffaaaa0ef89843e32f98a8cac81be8c82e1890180d0ea870085258e46f3dc467a42f38da11fce071d6117c4708de9cc0a0b048208626fed8209e10d58e48a7ea093120792a86d3120409d7e04c80b41518326638a632aa671f9e899681b03ffe0921ee7d8477e194c08658278e38ff1be18e92a15442e08eda6c084bf1dcbd1f5610853f5dc61c8cb4b05634e425f8da11bca) (p 584 32 0x23ffa40ff4983c730410c17451451797e3081123642173f0d30d3598768048cd667c202029c508270dc9ee0a057853c71ee88fe9a3180770ff90bf9ad530c7f733cd381204dfe1343318105824dff25984213be2f20a5f1cc6f1aaa08eeb08771223e8c84631f852f8caba8d5534fbf85a518bbf98633296a08c3f01767630fd827e2662177d235fe2e268669618be8268c10ae8a9b064df9c0c5efc32f904be652027700cf78ac0808fe26e167b4882be65a065fa8055a2402b60af8839e167b881e0b26748e20f88c9ad89e888ba8691bf11fe32a473a3c971a42d0b7e15852a28668fce70843f4bc44d9431b8e234852a283717fe1eff2158c23183ff594224fe2f0a72a2939b883f38a7fb8e612876b284a2afca40abea2821afc271923f0b43339491f88814e5151432c12458415c4b09346001dc6bfdb0cd15560632a02f40a520000c506bc18139c1943ec511ff24f4c30c10c35452d011bf16f15566f86b2808c98808491009d066648526046d50214bc135c10630d7e792d13430430c54c55220458496c31c125b66e0922f81093fe6e9a78826a99e49a092a307a42851e000530c20112021509bba4c5854dc10596c1d5110012ff0e33c5ec41fc504d343045043159664310a633284bf0afef9a7a718c672893fce46c28204b7a14c665097e1dfde34842bfc47508ce2c172519c232c0a))))) (b 840 (b 712 (b 648 (p 616 32 0x7e0448523dcf8344096f9020ce70c50f30c96fd4884afc39c11590ce6041bff4004891d38095164c29ae2c0e22fd2526fe704085f94b50da9287e2d7c9220cff1cca5062e28001c1a30680c4bf9227cc4c64043ee8f80e7c146806f840b42d549c0c5414983449fcb9cbb7524524718428d00d0c74630c955761cf3e4115e906f8e609c3dff4792111f51889f84b50539f9232043443184117f1610db4181962419d6a1df83162e7816e0ce7040ed444b42c2634040c980408106e43c70a0cc891e6ccc9727b8232b7fd0cc3ff86bfd0161885272aa03f1f7927c010b20ef2cc145b5794530c1947188cfcc646c0395ce194f60e1154510410809448fc6b494c31cbb45cd660582410435ea9ab7430cf6c94c4bff3498119bfd1b43dd8ee12013b2d4b74941b0109d702b8e8e10d4091024c3950a8b8252a830f4840f161c1b56a04f810a50724e08d61dd439f8a3f39942a7c4b738f5041db44c5e94580445c7f2312fe6034231ccc505f51e68e3dc39fece528f214cc41fa7636958554177972b88c69f9c6718ca1a956d0e7e70a7211b4237d5738ca528435fa45dfd8816af6f12482fa8a0b24a20860ca4a62cb39e3086821861be5980061fff2863821821c2c) (b 680 (p 648 32 0x7e1facf5e4a0c990e08abc8de5886094e39899f263e31d44ffe00c14563e58a3f87c96c488da0664868a42a00b400106008d0084a6dfe8e15435101f7844504252d855f901f88ea2e76785048128ee486ab09f6b89461fbda3c847f10fe5097eb2aaa086556e87008bdd8882849c410f004330a25ff3c6015861edd0450492c54d8154067d943c630642bf1217c6cb50c5d413f097c43ff5306fcdc4d594181e143819ebc48095a43834a041a0e38461758e20810068acd66aa1ee58abf921b2392c30ab0a505f8c7f0bfa42a218b3f8a52fefeab8658678249ac0a82b30fe10fc4337ee339f6628ba2a1f868083ad82a5a401558f0091ff9e383486330208bdb6e238b2f2b70dc19237d43404b70927f4d437595c8167e90a4f508d451ee2e9541040000289041562113f0457433c359812a041850e04efd083818147842a3228b820c081f6d6980bce4194e0861b20862aa8e37c288ab8a13c1ffe1da08a1aec) (p 680 32 0x8f04d60e116ee119611942bfcc8088443fee69dc455f94e30afeaa82b82592283ba23897fc67b22c221fe486f8218ab32c05f2141a4181c5892e49ff1e04e70609e6821f22c7d8a59ec9238c2a7eb8609248ac306b831be10031fe184412082dc62dfe0a20922aac09c1ff972b1ffe220c6508f25e8c35fa4bd48c296548416e1e8409484b448f2dc667f7e341870f241a1064cb7010616cc510002dd022728135c12a14be61eb81fc2ae0df28c1f4314be380441fd304a61dc43410481c1cb62c880520cb84f7c11447fc34cb6044a55c011f95c5258108fe58086046705cc177e11a6214ff21295f5225fe28a682186794c00241cb1605568324b84a1937f28c47fbc850d1d5129115c108a9f27861538f21c103e325ab223023c08c802f55c51d85427f821c1a3c73262826861a173848adff66304468e617fe1078dff1bc66a84906bf24d30afd411f1ee51511bc9421f04fd5742c81fe2af237964182400016d70a06263c03f87eb3a26aa50634294e))) (b 776 (b 744 (p 712 32 0x18706416187009c120184399c0e0140ebfa083f150071eaf062401e28280e2620043e2c58affa28286c02c88cb20c582d40bcbdd03f471c1bc25ca20f2d0877fe885f80da16842529422dfc793a62ba920c183163408107a4a9bbf14d704f30a77709fe217e8f9842b125c3087ff08661384e508c2381417394ba3d31c6735f526c49ecc19c54264180ec4454a8e4bb222184e448aa6fc45042a500e1e121f02612e988acf09509833865c13b4d5c523e4c18074418058950f64c481e12a80a4e401a66247d65843827acf081c122fd7061c035e0c023622649c4f5e340ed8a28380e8897460c420d0) (p 744 32 0x4620feea80024b688a48208209298b4860920c23ea1b6c0ca02162608ae960f06851adc5bf3e74026ea5387d00c03e0a6e68a603663ee943a83afe7b0aba62b29ee7823dce0a58a4abc869302008fe20ffa3687b093c2308421896985853f7506d2b8a1a645160700e192141010d6c01a54b0b7044f90203b6119cd0fa7730e0914a20a18b25510040804901504442b1c828144d609c106caa1fe62b8a3ccd1428d0101558970618002558480412548daa32c03b821e505a2e0a89143c028a2a580e622faa3c2b768286d830386c68500a604c1870454350d612126af061c186b34ff32a19c106a09818900a32c1201257fc1a734c2339260958eb0819e828086c1930)) (b 808 (p 776 32 0x3d4c580385c42e50b0c833600b3df24406021d71803256e43921a1d54724557d6514d09852c525705f2c11410d760427f96b30ac7d0fbf09b42108ca56782b1a6a3c9d317945f9a268a24023c3abaf2038d00443948863825c191024768342783c58863a860c8a02a7ae42387ae1b2c023868695c01c035011ae1c027539b73a90e01dc2cd720dc20f9c21c10d18100c094608782405410709338e8023846707a0180548160c1607555c8705bc59c74011123e392e188bf117e521af9574114bc0237cf5068195205e843dbe392e86642d0e098b8320ab808088b404004911028ab8466a8c42a628719a997380e0a58a4a7c821a4c1b36b21960a6b96288d072380a248affa6c087e1eb6a3c8de108463d8ce5201210842708625127810852108ca388421086bf1e2a) (p 808 32 0x5c628a17aa2c2f2c38a23801bff25262b3187c01de89c64455621d3f4445a23a6084c8b448228e66c47bcac772485b223c50b08405db0e10dce11b107c23540301c30306cac0108008b1a01de290c0e8c1600fa414307482808e8850c41ba41402b302846ee112d770285b0196f05410702e4cdbeebc86706f02e2c54e4148261c82400bc2c0e2e262f2f262c0b5817054872206a95c84055629c1264cdb92b0c80f2778a719b1e944178a8)))) (b 968 (b 904 (b 872 (p 840 32 0x1c4fe48382246850500b03544707821e14327ba6863a9434d3542248affa0c2810eac28fffc2c50a2c28926fcd7040830b9d780184c681460283b02040a2e3c7082d13c98b0111ce80e05021d585ca4c2cb0a2c289a66b82119465f942118def005dfe109f185654d4518217230dbf8eb3823d62c25ee98a25fe296293eaa83028826820cacbb8a0a8018e0860867862983b05ce0830866821c2c0845bfbc6085f4147ec722be62c388064d5484595b4207b51cfa696e5a2840f60b076056113f00881d58002a298182084a32c9f2c321c100662b82120184b56b0c8a9379b1860fea3593e7f501c13487e4aae542c0f14b0d60ea7ee08a288dfb351cc1a0424a1c814accd47545816302e0a92a1a24615cfe7e06141106340a4b425d434c43e2c88190a84c831a088231cfcf11135cf7122ac187090) (p 872 32 0x39a0e907044a43b39624c8e1a02a4431c9d11836f15586771c013a11d8a142837acb012ed35a820e1180c0f16242860cca950da103de970e445118863a2efbc4b00ae3f920a08ba39c02af8230a008dfb00547b02892a1e4a068ec0ac97631ed4430144a190e09b244068e542ab10e98f859a2729c18d06b21871c83fc6634e4e2a03807dad6416f87e63b873722c668160e31fe794c0d02f8187068b95002b1300e52c13729a338eba250adf9ac8b09034922601a010259060f16ba1a0d83060b71d20a038a7a41c06e8e0c38058550f83e0c583aa5dcb799249fe432b480da0c48228e2209e68b0)) (b 936 (p 904 32 0xdc2d440e589065ed241422c3a2f872a7980294d83069ff6139a1e11041c4751fbb96c45561dc7e06784c361f163c3e69a994a0de838ac45562dc4c5a105745063422c182648180f19b041000208cab92e0861fec373797a09db006497d582706b404408029586806360c82da78940d182c0b4506451ab942c320f490a6c3864001a2b0901d1b02b0700931987d48715052b110ce061a40c2d7482845296ade7b831f39e688dfb351ec) (p 936 32 0x212482807a4181c744211c4c6c00452a2c6814bd303a30484541905fcac2136485824d7b0638e088c359d729c7c1544d711d54128e1e2402df50a684821c905019f0730a7c98b07a4d920e1288893182403c6c21403687e4a6210e11dd7041dc5611c18206018a85d041c8fc4fd5c470e8824f868e2086804a436a438052cd494449a086806627420603b855c87743720f0e1a5d55725cc01baa1c03ac41bce8c38f0e6eb94ebf0313831207d70171e242382e08b7e23870))) (b 1032 (b 1000 (p 968 32 0x1f8f560803e872a392feb2bda6983523ec732327e71ac0af99e090f164dc5d0892788ff9ec484779942ff89ff2cfe1594a0dbbc2780010f1649e082182a0428540258649e4820ce5821c0c2db2ac04d715c64c9109acaca8e438f8786c83050cacaca0510c72730fc340c1e3c684c88d4870087a284c68900b902051988848046110d8a3a86b80dd0476226512fce0e0b9a240b9514f49038cb74554c607c20c83e30641f283209273a14820c0b3264de83da5d28ba2d429ce0a63fce8ba2f45704212897f98cbf0063f335a128623290bf08de359492baf0a01370e580544454a8e4b824232a005ae2c04ffeae0385f041288cfca60404a5664c480408b1823048064c6841a24719c19d06018283209caa971c4e8b0) (p 1000 32 0x1203832aa623a023443a8e638c8f6418186754e392e6e15d7e0f2e38ee9206055800078a12072102b742370f1a10924140f44110dfcc03aa247b81c53ca7a0052b3242c064640b2ab88a28a384ba8e63a320c831a0c025a160a1e5603128a8e4c057fc28c32c71e955b789cfcc6545c15e417045806fc5cb4b604dc147807ea0c82eb4bb61c02bef8440f2808498eb8b00dd8300cbe7e120213a73f2a7f115410c1127f9c19824515c30c50e418d3411434c5177f1417d705d60568830a719a112e392e0c1028f5605a8308f00819f1ce757c1904324f67d2c90980ce30812b2448fce498064b90a0e585ea1518922638213fcb91e42ff88491dea378c210862308846109bf18421fd4702836828f5629003b716394e0cf800304248f8449110)) (b 1064 (p 1032 32 0x8991c29468301c4468500d78193c6b704b1f8b35cc712e2ccad0cfe36b3c461f7a400d78a5e23fd55bc72ecb46c09ec38780640701d0a2a360bd8e29c754710c03031ca70f2227b52c8af9420bf1d817e4c011682162988307c108df19033d12268397161de10601055db70e03bd935964f041ec722ff11ff31916064f46d010953166cb8e4b838bd284a28582e8d07c60903e3c1907de0c821ffea82183d979820861c060e5820860860a22847895fce39618303020bb0aa22e30968697161c133e162ce1262c02d688224e0e761b14440674068016190434027a1ed1288e2c21b80ce96cf1c83fc96042e0cec1c3ced1c780a9499030547238f0) (p 1064 16 0x1c00c24818063a920a419383209144a1c93892137adc0e15b0645582852d7830a19b1a142080c8290820522bd700501b56c291ce449070))))))
private def mkDB:DB:=b 168 (p77MapMask clauses) derDB
private def thDB:DB:=(b 424 (b 296 (b 232 (b 200 (p77Rp32 7 168 32 0x2040811226e0140540870e284810220081020408102040810204081 0x20502c04440444c4d448a64d54487f8009025354110a160902208000) (p77Rp32 7 200 32 0x1c38081030c08112050810204481033e9d76eed58714287011a34081 0x18026008251bc4170451293a31027edc00318408a183899089a992800591021111555731302713b220640222222e2a24262f64434092dbf51b468190088a908bd9103011025b2216098279048014408)) (b 264 (p77Rp32 5 232 32 0x8b18c09c216042708429087815842109c210c9ce 0x2380980980980884602108408f2cc48448208430004c013004) (p77Rp32 5 264 32 0x4a52aead49ba5498b14a4303e6318cdd90a42a8c 0xc160b05c153400f13c170582a7a18982e0b050f04f0480a02c4c047a82a889e09809e09989ff43013f0c04c4c130b04c3004f04))) (b 360 (b 328 (p77Rp32 9 296 32 0x4804020107890341f04020120427420106f44b70ce07050281609048243e082c874341c 0x30420627c00000057c00015f000002a0e0f05fff8ff2ff9f1ae81afbdea6303a423ea1359ac46231188c474b79ebeaa358fa3dae8f4791d1f1f11a3d1e979e644c451121908c8c48504c5c508c42118424211021086218441204613848556000e0e58ae5656dadadbe282ca82ae82ae82568256ae575e5732844c451120908c8c48504c5c508b7c1705b0b0582c17c00000ac2e618c7f18ce319cce7000553400f13f003c4f400544) (p77Rp32 8 328 32 0x90d010a0103100c0a0c0c121d080a0a010f95521f1a180a0f0a110118082209 0x285f04784f8189e05e15015016018920020c4c4c13c240c4e77bf217bdee58ca7bdeef58842108eb5df654b7086d2ae1b6b48a4b0d39440013c2bd84955504e0a0627853f047e0042426e600000982)) (b 392 (p77Rp32 8 360 32 0x32efa68e906fa2567ba7edbb836096878771507d41447041444760817c2a0129 0x106eb6d96c0a36200c48bf5f874763b338543b4d2ed34ebaf758302a0cd7b4cb461309cd2e0442cb14b2c22d115114b3c04928c14820871d033482491c75db4c56c30a7492be348420814c9cb1012cb45119b0c508254610638e39d4ccf9c6529ce219cc658c6128cab795da008608212adb618a282288102186a861bac866798a1a008888008a08ba11ff0400410400000000010000000c032049a68428a6a6d9209ad84046e929931ceb924ae6431c4b4b0101436f25170d373025251200618314141c14222222071c1c43c023408126bd38704b5696009d1afaecd9ad3acecd9a6744e318965289e37952d9fd6b79d7ffb4a80cc94cccc5448bc08880048b1bdf7baef339de71bc639ba62108537adef2ac6f7dd6739de71bde398a62108537bde558defb9ce779c6f78e629884214def7acaa2ef6c66e62e932222412e22f40441ba896435200230036358defb9cef38dec1cdf3788429bdea2a0dd4db68b91c490d06eb6da2e289c490d198999bc998ddada9c910a89111106cb4cb45c91a4868365b2d171451a486836ccecb2d25e24a0d01998d9898a8b811111000910073844349c671240300ce388000000a8039c6200d2719c4939c710000000ca85091fd3f13f00000000a) (p77Rp32 9 392 32 0x82bb57898231a0991b45281a67042a4d1289471bd0a8a3b13080402193c9e4f29a98a038 0x1fc280c5454ac28545424545c04542802bc3c7c445c0c0c0c0c0c7c148c3434550fe281952a80a952a246972a04a8a007c79f225c183060c19f0a346954677f080c4891c24489129c481121004f1a14e89262448b0e7428a40a28ab8208a08405e38288629830c30864925ba4995b4d3490d2aaac08a8902b38ab2b1ab32116cb7c964b55b8e3900d880a773bbb082412f1b122c54186804830d0ca5eaae0934d86c36179b26c1c8bc5ecb4b39de339c0099c635ae770000000423004ab5d7ccf5df1d43d72c78d75c41041043c74e73ccc183060d214061d4a1261c0c91264cc9162c587261c3a11e1cd9dbbf9bbb9b9fdbd7800039b9999919cef19ce739c7f59edf000c5698e7a9ca84210c1201cde312c1f28cdf210e210de511518dc81c5a31a461e9467e8c6718c6d38ca8c6e40e2d18d230f4a33f46319c6369c654637207169c630f4a96f46318ce31b4e359533533331b33b00034331193207222950528467294492962318c22128632959ceb39cc739c7759dd70000639cef3a0c5673ace733ce71dd67b5c00000e07150199885b9898ac838112893cb209348008d2893c904ba69000d289178040294a001a222a5640020042000044cd80cc6cd4414ec444899b0198d9882ac8d889133603335310b539b31523fc08001c0c0c141028141c2c2c2cac040c102815080cd515ccccdc4e9d1488375b6d9603146)))) (b 552 (b 488 (b 456 (p77Rp32 9 424 32 0x3796070552a955345540211005e65254c29a2c506049581478040a7337e0d067b161bed8 0x4cd44cd0ced5454ec54d40000148b74b64b6c1c18709c44246c6141584594404b74b60b6e9add600009235ba5b05b74d6eb0000491add2d82dba6b758000248d56b8956b1216b084205c4b15c56210842421655ba5b09b54d7580000921b77133bb3735b7830000983737535f72377b377677911107777b7700000336672377f3771679111033733b771111166722df2da2d96436d2497909546b5d7bcb5d73850c30c12cb5cb2ef5d75ce38e38ebe38c515732ad772ad625ace3184a52aca58ad62108425956f96c06db20964d700000006ab5dcab5884b5a429214ab2962b58842108422adf2d84da2593580000921bfe17078bc5e5f0b8bc5e4011a1d0e435f85c2e270b85c06430fafc201008040202f2188c462f07a5fcd836edf79b6edd0113ed409b6a6c6df5f14f983060c18be1cc9932448b792777beef7bc6579c775ce4f10842b8ce72942d2afe0005804020300004020508814220f0000812130380c0607008040e05048052ffc0307c0701c1101c230ac020080b03c0700c0707c0f00c1701c1201c3f07c0703c4b53ebff8a0654aa02a54a950254500ae3cf910a14b83060c19f0a3468d2a2cefe281952a82b952a04a8a015c79f2214297060c1833e1468d1a5459dfe2a0e5656823606562a027e3e664616160614141414147e165616163636566087f8a839595a08d81958a809f8f99918598058185050505051f859585858d8d95a1fe2a0e5656823606562a027e3e7e460066000614140e0e0e0e7e1636365685be5b6dbe4f6dc492edb637f140ca955628a951a540951400f8f3e44c97060c1833e1428d1a54efe281952aac5152a340951400f8f3e44c97060c1833e1428d1a54e) (p77Rp32 9 456 32 0xb8cbe7138934bdb0633ea4cf0652a98156551a92532804fabd52bd6196cb65b39a592090 0x2ff83b05e1dc3b8ef1661dc3b8b31660fc3983f03e1dcd183b02e86c9580b14e11c1d83b1de0b01602c0580ec132dff0583c2e171788c2e171188c1e130785ca60b039ac76030f81c1606058bc140a0502816074bfe17078bc5e5f238bc5e43218bd4e1703b5cee034790c3e1311840264f1184020100804c46234bfe17078bc5e5f238bc5e4321a9c2e076b9dc068f2187c26230804c9e230804020100988c462f4bfe17078bc5e5f238bc5e232190d4e1703b5cee032187c26120993c2010080402623118bd2ff85c1e2f1797c8e2f1788c86437781dde770190c3e130993c2c160b0582e130b88c462f0625fc283162cb91162c410209050148740100e102132010808102c41d337533295d935306371300422cee9b8a9497a9ecca1384290a4a5295c72036d3205249bdf1df4cd14d1c924514533c23580b118ca5284034972518c652b8f99ba99968ec829bbb911111dc4cd4ccb476414c88888c4dd4cc8cf476414ccc88888a0de18638618479e09a09258028659679678410411904b44825e1a14402080068b8a0a00ca2024b04a26a000a114511b38c63104631bee50bca328ca300000004211958c6008c63b8423094e51800000021095cef7fcef7a8631dd6379d67faeef92a4217ff72bcef7dcef78d43f9cff78fef98e66318c639fe338ee577bee77bcc739fe73fde3fbe67b98c6318e7f8cf72b8e79eb8e38c38e39e58678e58eb9679eb84104104b87799c73cf9cf5d70071c70cb3c70c79d37cf3d71041041270cf32df2d82492c9eeb340007a35be5b049a4b27bac8000f46b7cb61b6c964bac8000248d337133433b511311b531500000522c2319c2319861296e318c2518000000afbacaab5c4ab5896588da30ae258ae2b1084212caab5c4ab5896b38c615c4b15ae2b10842114a)) (b 520 (p77Rp32 9 488 32 0x6eb59a5168a45255267f4ce1b2f45b7dfb0da768e4cfc53a81e2e270c9a4b40930122cf4 0x1f0e3cf971e3c9938e1c7c74e0e793064c2031e4c2040810193263ceefc30471cf2c71ce38e3a70e74c11442464866c50c30c300600233f1012494ce2494d34d32439c5c580893cb0493899c910410424cff0f071f1f3f2f1f1f3b3b3b3b1d117b030f9b4f071727311b1b6f170e0e0e0e1b2c43bff0f071f1f3f2f1f1f3b3b3b3b7b030f9b4f071727131b1b6f170e0e0e0e1b0b4a43bff0f071f1f3f2f1f1f3b3b3b3b7b030f9b4f071713271b4a1b6f170e0e0e0e1b0b42f7e020681416080281426130993c761d018641601070202a1d028142a17138144e270284d2df8081a050283010010281426130993c761d088641e080a8740a310285c2a270289c4e234bfc0c1c1c1c182c441c1c2c2c2ccc9c4c1c0c342804241c7c1c7c441c64441d0fbf814160b058445e0b0582412091a8ac2a140288028050103c1c030183c340f01868340b0fa5fc500ca4a4fa9ca4a43c3c3c3c1c64050c64500174b8f49410104cb97410b8a4990bf838161d0e8ec581d0e83c1e0f0781c763b0296494021c8705211070501c3b160e41c2c0ea54452ad0528841084207228e68d0529c452bf85062c597222c5850a144830260b01487401716403902e1080b0677f14032929533e2929040f0f0f0f076343018d68005d2e3d252e5d042e292643f8a019494a99f14948787878783b1a180c6b4002e971e92820209972e8217149321fff0583c2e0f0484c26110883c1e0f0780c0e010189c261f0382c16a305028140a0509c16730385c3095f7fc1d82f0ee17c148170760ec2c85907e0fc1f83f03e08c0b81101639c398a708e0ec1db0b0580b01602c05839c1da1b0ee0c96ff84c1e27138c47613099dc161f3b91406771d87c6e171622c1c0e070381c77098ec26474a0c3870a2c593264c98b0e0c387020579b5e7d41ff61c2040c183373e4c4af3a319def316621ac63296e6986a17dc8421081998c578ce05a4295842338441ba5c121084490f33a66569b360c387264c993522c19b16440db4e4d1470e1020408103930e4c99b3b8f1e04183264c997061c7830a0df931d4c7840810204064c193263cec387002c48116041870208087264c48b1c2e8870810204089c5932277fc2e0f178bc16030984c46432185c4e0b0190c3e1309c8c20100804020136988c462f0825fe0f0387c3e0d0d86c2e170183c02072f8ec4e270d850370b0b8381c0e07038ee1b4d91d2ff0781c3e1f0686c36170b8ec763b1d8742203078040e171889c361b8585c1c0e070381c1b4d9112ff81c1e0f078342e130985c2e170b88c0e230a80c1e130381c86080402010080388c16204befc38147474ecb07474ecec6c7c6c365446552820748c14742075dc743838383874750fe10189124c709123870b042c2b102c4c001a14207084c20408102040824e) (p77Rp32 9 520 32 0x4c9d20ab127be7231d8ebb894875e8d49e4c4f97ce6a681c1d4723734525f5083399cadc 0x6718c6208431485e91946328e200000038de12b733323511551b53553d5000003f23f8b819797af8b97978584848484b1c980b18b80259295bda5a325bd85859793a14b2d714b2c20410410178d715324b75345174208b2cc9609003ac10614a0048d7f0002c02010101c0201028440205098041e000100c02090880c220507805299f7f8db0560dc2b85708220cc598b1b611c4184104641c2d80703e0bc0982f3e604c0b01602c0585b82f02604c999b7088b4cdfe6a0a81c4a25160e196cb3582cd62f061c470210e8a070289e838e2281483932f74a66ff350540e25128e0b2cb65844161101030e2381087450289e838e2281483932f71c25fe000e02020604020216061a060608040a0812040416061c12041c12088608549e48a89015090d63044223842f7bdad680430853108c2b2b1a6a86c66aa39a09a301b926ae6af3b699b1a69a6bae29955b7cd602a0448257258405288258040d0572400000ca211650d4b2d1bcb2c22cb24104015114544b2cb2c208b32660ba6662aaa424a4cc46644cc174cccccc4dcc48d4cc444c4c8b14b2c24692cb2cb0c70c15c520b44b1452c52c532e0a160a1616aeaeae56225e46165e16222e768e765eac5fc6761c1c1c1cee5e840c0c1c140c0cecececec741c040c1c10019c7474dcdf7d9cdc10604c1024d80d0ce77ace77bd4426467cb82a524e43fce4598e0395191c8e8f3591c8e8f4799c4e2709ba4464774a182253299648e478f91c585c178a410474bf82061428804142881010183020c080001c082042c00208100850a00ebf838161d0e8b01c1d0e8b0581c0783c0e1705808521107038760807044221a0e8512bf8801641208808241311884e3a1384cc4411197c464107314e27d10082921a1008c463e13259f82a0c8561582a15856208822088220810058960585607906110a23582a2082a6d8100a858160401aa9fe2a0e5656ae82565682828282401d367f36da127496a62a2aae222a2e2e524087f080c48926384891c383860e847a130088950810982081c383142401df8f027cfaf1e7cfa8504d5933e16fb56e20b88465c7081830d972e7cef10444a33444893270429182b014f3a74093021c98112244932644e))) (b 616 (b 584 (p77Rp32 9 552 32 0x1008040b058400ee60b03015001181d9c0b0984c340f0449806e68745a94772c478b67c 0xfe93d27be9fd3fe06020e0606020a060606020e0006060e00040604040a0402020a0086474e786f49ffe0780a0f8260980a0280400024008160580a098040100a000000000000024a530433e3dc7fe08000e0e0e001202020004120606060e06020000000000008567bcb877970f905c33b86753fe2a0e56568256565610365e56065656027e3e7e468e5e04040404047e162a2a2a36365687fe28181024c98a0a142950e00f8f3e441cf060c183067c2e70a346953bfc541cacac2c2c2c8010ac9cac5404fc7cfc8c49cc1c1c1c1c1cfc2e8c2c6c6cad0ff1507030327270b0b0b20042b2b15013f1f3f23127307070707073f0ba30b1b1b2b43fe17078bc5e470b8bc5e202821d0e435f8dc4e371780c16430fafc180c060301e2f0110c1e23118bd299b89981998d998911110b8aa888916f96d36d92d96d2491b48dfe120e26264e122626200826262626260626120216241c202020202012364a1208080085be5b49b6cb09248da52486ddecddd1ccfddddcedfc00000ddcec8) (p77Rp32 9 584 32 0x5029e0bb7bab9440b5e93df2ff43aa18ac30c5c418a9331ccc058554d182a85c1a41726 0xf87e1bf800160100840262900804120f078141e0f010240201038041209058252dca8136082851ea41c12e7d119171db851efd8b11a34e9d140a5b2d8202211019f5162d37a2d28659790e5e430885c86b55a8b45a454bf0811452021453882171c12c7288edd5c53904037ccfc20451480851481c12c72880dd1455c54107c832b0f18d25b50d349bc136f7404c94c90d30cf4c310410924d325a24d26a0492cf249235c28b0a2c5918ebd18b5e2c89712ec084026c70e1c38993022448912744893bc38f0e7cb8f1e2c58b8e1c7c74e0d793062c18b1e10204080c183062c58f0c744c846446501c44444045c000044444448ce77ace7e8cfd807e649ce73fc00000e200c07400ab8a5ae8965c22970a617649221259c59d79649221271c312652cb5d12cb9452e5542bc104934b2cb2ef2c71c004b2c104c925be79fe04c0082704608c0d81b00c10c27813056054048470340440d0110020440881104208c118230460440080107eb415c7fc004104004104304100104104104100008100332c4cccc94cc44cc844400441c89989982076a0e8186a1981a2218112a82abdb88a8903b889bbb912aaaa408a8901b8a1915918e39618e38410e78e38e3d619639e00000038c186678022d1691016170b84c122f43854022d0a8800107048fc5a7902010080409824601c108341a9480952a803979e040950220077365608102043971e3c68d3a31cf3c53db2d11c70cb0c618f3c104f3cf18639c33d08612114511c76d5bf3143cd7083573bdd7410411c733c9bb9abe8218ba998988a0049149ffe1b0483c46231980406030c80c3603008346867048402010158683219098648a090488d2)) (b 648 (p77Rp32 9 616 32 0x31070b0cc081a4fc6a3e615c81c5ca50bc6d36a39587d74011607551170b07d3ec6c48eb 0x4900890a93b9ac80e9b99fa91f16f07f81981880808aa30e80a211f9b820500a2a2889a828282851088a782040402a304478f0f211357a35ac48094499ac21786f1884a8cd0cb2c220104114225314f04f44132ed1ad624042512661785f1284af00445118f08204318174298284b2cc9d8072ee5dc5b83d2261ec3d8280181445b85f08e0cc1989709a874348474560300600c0180301ac6f0320cc060d91b2b62068686344c36161632281e0e1a0a2a963e8e1e37e60c0c1a4e4e52858d3b1fe9b363038a1e3c8852224407060c29b064518723dc2853b5b6c41134d30d354245b4d35c14e70410c3328bfda9045517ec53c444508c239c861806d10e2019c0018c05423304113233333933b030022422022cb21114b442bd7145bce24920828b44c887264c58b1c8c19346140cf363064f364c9a7265ce81a525414adc8525025ad4a5a44b96567cf972e085bf5a452991e6cb990c044850e44891024c0878e1c0830277e38e90f2ba5ab4863d2b0239328e4924a648e39299264633146d496271c5c31a66368d632af08574b20514e5411553802491455c924510914c80cc444c7c4c8bcd1556d4880ccc51cc4c4d0d156d54881a525414adc8525025ad4b5299a56540d292a0a56e4292812d2352d210862a1dfc000b008040602008040e0f0281c08020284012120912c20210902420090482c2094ef2a883fcc684060c68d1e000813025f994364c8e0c1c1020e7c20230602042260e) (b 680 (p77Rp32 9 648 32 0x1d04c263d0a8542a130984d062e1482cd0813ba0c16a05f37a12794e270fa9c6483984eb 0x59408885da9159152a12a542522303152222b522a5509514c4ab88254a84a950935412a39ce7f58167395ffc902749c273ce257c0000000015f00000000aad701989cfa9fa8f8980033300291427390d9520b950b20184005294109caa822aeb90a07da24020d38861a2899f48c630046118c210256738ce70bd212ad5ff020c1830800183060c0820a0c18106040830677f84808083838382040589808204878485818184848285a172065f2727287e0202035405fe932b2be7f68295549495bdbc442886540819d4350d43230020097101a252854350e118949128571284a1795e51382d5224035ad347a66b6b929a26352831951920b6db66b6d9a336dd799718e30c6a94d23991920b6db66b6d8e68cdb75e65c638c31aa53499610ad6b2ad6512d6b99c6b108a84a4a8c905b6db363ecd19b6ebcc72e3186354a691cc985376ec080230155810ead58006ddeb75c0bb98303481036779b736150f8d46a954a92930190f914940702d5c6b31e393c9e95a403150a1284a92a454414070f8a31500031da942a0201e956c9b201d4) (p77Rp32 9 680 30 0x14e0e17c2992690809872350e084441c0d0682c0b118381c13050043a1f1983c1e1a 0xda408aaaa94ad9249a692092200a9a096d9608309992af4c914d00506a0020d528946b438de6f3f09042a110b6d5a9c431f90dad3b10d0c4321974baa34ac1a04891162d605b34ecc7b2084191ea54a952a548172e699d44cd552f06d9418ec6956a9dc8efc2d02083c01bffc16fb000208db6cb7d8008206fc01404ba18a8027fe02a009f807e09f801e27e01e098a8624828881115918026009c331304554ce112a8e8002555515213108486850d0b2c9084))))))
private def hot:DB:=p77PickHot 11 6 0 64 0x140ea48b10a514500840f113423c36bb67562644c33c6722e9d2b6667e2183f08d0e63d85588a104cd9c50c40f2e098a91367ccd44e87715c2544f07174621c3e87217020c4f8976801e83d88c112e99793320ea1f1c5892
private def rpDB:DB:=(b 902 (b 806 (b 742 (p77Rp32 9 710 32 0x1105cd864130aab2110d04436236a0c8343c269043843302441e18080e0a43c068b4281a 0x44be57b8784a80acfd019fe7ae2d990d696c7a392ae1d071be82828eb825035a52a45091dd04b4b6fc21212236f6dcd1da323c6d7a7fa3747e95c8d48d2fa45a750bca3b4ba42edaabb6149e95be3036ced3a29dc83476ec1c2aa90adb8353d0f0a3525a461cb6424bf8f12034a5f1818d6c678903b5f6b686d0b1d34ae4ee4ad9fa073ce7b897b20214b2426d59771fe2f27ada99e240cbd9011fc4bf8e98c5ec808d44689856ca0b476446fad51b09b6aee77beb4366d6ad9926b5d9f60e7a748f157b3bd5dd9db36b56cc9b73066cb00adb06d71da8dc3597167d9ef164d05ce1d365489f27bc593417386e40c0b7504adb13b280ada3742) (b 774 (p77Rp32 9 742 32 0x19994b4110d0944a510c22d7a4a1507cba1f0f924b61a3a90cd618614303018218403e1c 0x69cbb99a7ea05d36fc0edc7618ba09ef576505eb02b73d862e827bd5d941580c1d1ba90b6d5049909b5b050484d558251bdaa2712436a448dc8162b1ad412733b3b9121d7dcc79232a664cebea6295cbd24b4d7ac7179e9b80252a09399d9dc890ed4ac86c5a6df3be37bc90f7c644ee24248bc8483bdada58465257ad45a89c44c87dc48391f909073da4697aa848525188c5a7b4919c85955d868751391246145d0dc754bb784804bbeb4491ddb2e88e31beefad124635dd8da7239cee485c90e5a248cb8d6a029188c04f7764721b2045d0ca0f2485c76a87b8e384b78df4ecfb0524263506a254475acf4ddbae8fc26c317756e986ba28848edcfb9702e4d06a76b00a75b00a215faf88edcf5ee361a0e5eb7343b92c2c2) (p77Rp32 9 774 32 0x1f610221a118b12099458789438160902e423e6599e9d3b0d0bec22e19c221b44044361e 0x67fb99eac700230f79a892723d1da3695721e3fc7b8c4e62fa3f4ae23b2174955db0a4f4dc024333297f16be3036ced3a27448778472283519141c3aab0b764148e1c9ccecfd0025b14fb4ac78d21a5711da5d2176d4ac92f0744ced2fb2f8d8bd232dc98eca19bdc6eb1c004333166aa2f22c7002325fc5f8e544e241a7e26012078cb170097f1a86c663fa68391898048358e195e4002f571121c24c3b02b1c51748200daa41e3492733babb28c537e6772254ae0e3b4deff3756eea9629ec4f87700dff44d3ef9dfdbf6afc9ca6351e90dadf5312946de925a6bd6380179c912733a4dcd9eaeca2a89bcaac47895a7df3304af492d35fe89399dd862e827bd5d942d61aac4662f4fabe64b4d792733babb28372a550c431670f92d35fb0c5d04f7abb283328ab15cd4531728964b4d7c493511f5765057e6f68acd371c3784d52c1a7b6bc81a53d862e827bd5d9429b1ce9ac33a8c5d04f7d9415b30ba2bfd537518ba09efb282f0a83cfba10b08a2bfd52f06e0bc13b0c5d04f7abb283b07832bba70b9b50683))) (b 838 (p77Rp32 8 806 32 0x1f171e683e6c1a2b69255823294630251a162551ed1f8f3752a2302c2d515191 0xaf7b830728e20a29c8003a5a9b98ad17122d7a26636c10cc7df442598db041f179a147622c6ac9ac924b08ff2bae4a42dd5324af18913477d9c5a28ec19dda2e8918caf8df28e1c8602d175e8c5cfa6751c55e5fe5cc3d2999235c26a6b9bdf345cb1e211012fa3c4e489a53148b84e392d0b82902ec9292221d62133180bc7634a8ea22cfd019fe8e4506c97984f25fc7b97dd52b98bf1ce519dc890eb1a547533991b1b0f33366aa2d638011b2ee594bf8bf1ca89c47e53896380196c6b3f4067f9e2b6c5c00622cfd019fea2d1c8a0d95f246ca697f17e39513890ce72aac70005b1c337dc005cc9f1317002e4f642e8978a570764d265fc5b69cadb190c8851120a61d992f1ebac6273c325254ae0ec93190) (b 870 (p77Rp32 9 838 32 0xe6a9c221a0c214221a4c84434118c045704a509408528a109836355aae06417278886a38 0x37dfc69c8d413db276098296a6c95451f5749b9b3473a3cc0e8d57ba2f44ae24e677439db0ca8b1aa161a169c80ce39bdf46d065af44cc611161d1ec768b915fea9bb0cf5ba5b5f9bdf1e2d7a2084b6283a989e15533416bf702e25a2e7c8aff383d76e1dc2e93375e83a789a1676edd8d24fae5c4b45cf9c3b8545ad759b8f3f5b83a5756145106a3d5b2c758cb3d5faad72e45d379a2eb5f9bdf505be3fda18ec1a6e267b28a80a6a5766f83a81e40e4b9d23b952aaad737d51ead1d3416f8ec080a29ba5acb7a0b7f0202846a982240e4df5436bf48aaad6c282df1c51d014472ad309581039a9c01a272847085810383a4785a3b987a8f4e981f019a2ecf6516f28590a0cb2c7968f81069b7c8b389038665568e28220ca0fc1dd226b50cc128ed172bd7caab5b0d379ed023f2072f2adc5f12569f57238a69452800cf888e09b0c02048c4908569e86979576c587fa6481c31a5d03e45a55a2ebc776474cea38a082e6ac9ccee971c5125dea95d44577dd5b4ace4ae35cf02088a5cbb9e8bc6f89818e0b48ac37266e54ab91343e550e9f8744689a7b0c885cc716c9326c106) (p77Rp32 9 870 32 0xfa2d121821f782e9dbc0d85ae90b8ee745b2110c58330c0b82eba4110da0110805468fa 0x579dc883db338cf64685b83efb302f975e89c076e9f63801395e5db948e747d63d57f21610890a6e002865069cf22e86c80d93d782e79f5effdfba24b494337a60d6a1a720338abd3c2537788680a8b1aa16131c866f4975147d5d105916efdb6acec5934173bc345cfaf44dbb9effb82a8924eece73dbef214337a5a25e51f575f22108c1b65be4069d303e031a826af55163542c37bc7968f810671e070efd655a20a1645bd737e9b68b9f5e89acc258d9f56b50a0832c080d30da2ebc205d5303f02084e40e325e72ecc2e7d62bc6d78454bbf79e45d74170942ccddbb82c5d9742ea75058b504b3b2a8af9df1eed52aab74ee7dca8cf71e243e50cde903099642832cb4deb2c71b84f6df2d05558df0e243e4001a3dbacafa7121f21f9159a1f121f7ce788002c63d0def9037a250df29edc6f459c79029c293eed96130f00153b0176e5239a1a3cc0be5db6cb5e888b6cecfce270e3298e9ef0acec10b2739f20b45b45a2e887ca101b5f68b45d107b97b5527be9560e79055edb699374975148d8dbc677ef56882169ae0e1e0c4a30a58cf65150141b749d93f924d988cd25a2e296a6cb5e89b2e772254ae12153e524e5e636c39c)))) (b 998 (b 934 (p77Rp32 9 902 32 0x250fc345368be04c68181d162a121a9c4c9f44254b835211545adb110944738c68c2f023 0x1c7e3fe4042137372844773c50804396087a46e40e11dcf1405d0c21cbe6e4d2db298051ba09d12082d63801ce542f03287764740872f9b885f9fb5105cf4c12733b584a59d12082f8194216a15638007764740872f9b886a48ee04204e76d4c10829cdc919df3de4a4ad9ebbee04205b2f63d1ca17416b2cda9235a3c04a9241ba087a695c296a6e772115a9b806dcd79792e5aa7333a612f682e6261b1db9dc8912153e52791884713576b20b31b6083df36b730c36f58c421c047a695c296a6c9723f0213a5cde9430ea24d2aba5d0727bc2a46c6de3e563b90f1fe467cafe5240240e3eb1c121572534a2f27007526aee55c2612b4804800890ab9dc534071f423d900902171f59c9556882a3e82e3eab440bb1f1d1c0b90c8e83f1f8f24202ad1c238ec627cbc277c9489744820d2f02c7cabc6ab5659b55a3784c71b1c42d429dd91d04425f5de32083d87702102423ca4b43d632fcc2a1612f4b9e9558e36fdafcdfbbf6cb45cfb6e9dd91d1e6d7df7c06b04b020b5e89c4e2aa0ab2e23c3eb59e6130da6dd2dc35e56adbc2cd8a2501c24c5d1210156f0309637d86bd43479815d1380d451f575f084565505c856b602d5a877bbcad55eb6983c25376e96acfc2cd8d5d4489405d12102f2ade0612c6fb1143479817cba27010dc27f22b354c41205cc3) (b 966 (p77Rp32 9 934 32 0x6ab8030c15a16446182536c8ea047900e8464babb2cd25040156b1299084e463310c6069 0x80bc0dda95d130e26a7200132f1213c3bacc80a7c2c2ad7753e2cd9f88780c26590a0cb2c0bd05ac726a7240e00cc80a02f85855aeead5655417978023ae008d783effa261c4d4e4018cc80a7c2c2ad77563c0bcde00be1615dd423aeffa261c4d4e6d0031990145acf3d31004cbe0ab5dd4f17df567aa0eb3fe0a3b9e284021cb05dac8ed31dcf1008e817733c253563801ddfbaf4fcce70525db9563ca9af62c11991842c41bf1fb9cd10198cd884568dfa0f5d5661c2999ce0a44a69a8487e49b9b3b1e54ccd884433b8bacc7f4fede9b339c14836bfa0b598622402400423339c1486c93dc9b076b048861165ec795b49f78c5217ed282f81843965030c3eb3aae7e50cc8c3bb23a043962137e59fd9d63800614f0d5db09928648ba1b80922ea235d94f39c705d8e1759e7e98cce243a4397a2559a82f81943ba211d8a216a164740872c30caf27defb61548c29bace243a4397a0be065085a8591d021cb44317877175b5093b0f5d44bcbd05f0328424740872d1c9eb9f75c7744167b27936243e2b97a0be064141aebe894a26591d021cb4431dc487c53dd4dcbd05f032841410b50b23a043968862747f5ba8f6d36243b23a72f417c0c804396514221821485c5f4dd6510c50b23a1318d3028d23a22184736d2f7844becd08833242d10c1f6a28e29f319d476ec6223d3cab07b74ccc60c8860f4958c6fcf88bd4810421b0ee4f6ba4e44dd14c) (p77Rp32 9 966 32 0x1184436213c04030cd154144e0f0886c361b0d868361a24070445a1b0ecb14692c2206c5 0x2adfef921fc706b772a16ed4ab20fe0d59c083f22bb0ad4a0a342035a3bad07057d0a4fc5f4b5d69d39dc8942154ae0e1131d79da8186173f7603331ee490ef3a27b73eee2fdab4f664e531caf4674cb3cee531d0a24e67430cb0b1c52b998db0e76d7b8d1e21f9c1f620f73ebc2ed7d685dbfab0bb3f5216b7d385dffa50bfeef42a423a7d0a0d473e7c6b628e42d2529230ec70f0e9be620101420c30b97991de5fd2c1b61de5cce9fb583486d455853e7decfa8c844c43e167dd7225f1a0133cc013877b3ea5bbc9e129b01d18bb72bb280551479b53e6286082e659fc9c901f859f33eeb912a678138400009979135e3fc39ef1aeaedcaeca3bd9f5f85850cef27c61813c2cf99f75c89533c09c2000046bc7f873de35d5db95d9477b3ebf0b0a19de5ef1f859f33eeb912a6781384005e1cf78d75decfaac7002edcaeca3e161433bcbde4e8989a9c80c01381c046bc5f87f0aeb32029f0b0ab5dd58))) (b 1030 (p77Rp32 9 998 32 0x4c3c26020cb16ece34272f2d68708868361b0d86c361b0d86c8314353e0221c300987699 0x174784058f94bc6bc255a39b0ce8fdac101862191fa9fcbc2100c11abcb8284906d47cc51a7873c3a01dfee00ddec7d463391faa9c9fb98b01120da8f98a5500a933807845341061837e44a3faf32412aa601b1a9dc8941615fc207f254fdf4f44c4cc6249b0022ce85aa960423149f8f039e1ffe91f9b23f553900633202809bed21a7fba851e36a3e628406b55c9e98760aa5b30e06b45ccaffbed5a61f55607d2bf2728054196529e6f64ce00c6fc9baaf7e34e4070386016fb3438966405121b53e62ad4f00c00284c8d0d5604f9aaff20a106184c6b615066ef6f0fabc3201207f7050921b53e62bcd8618acac5f3c5e098bd8ebec7f539f75479e129a72cfaa436a7cc51800e89399d9dc8a5a9b2598db1fdf374ae0e0c32790dbff33d0bcf98d457faa7fdfaa21861dfc41d5fef0a6bfda14e3fac29bff4853cfe70a75fca14dbf8c29cff08534a770b6a7cc50c48f0610ff7717ed5a08fb7efdd8d81247a262630ebce92a571e1d37019b80285e8f7bd0c32a4127a61d82a96fd9987037372e65fd7a8fede61caaaebec7af1f4fe6a4df8bf0eb7aa49292f31b61c58506e6ed7d5061dbbb0a149cb08ec506b5f46a5fcf2aa4cc39f848ee16efb0c2ad0d0aeb7fcba7f8c4e78cc6d87585458506e6e511) (b 1062 (p77Rp32 9 1030 32 0x7af39b2118fb1c60ec325acce86cd042da830f204241d0ea99892e3589462d02ca58c26d 0x3fe9fdbc4351951e71c705076138186fb193350930339904c3853d088c01b308f08afba362d2308632af6ad1d40cc1e94a5709360e55402a4ce00d686fc92464ea1479a6e8988133c435b0223006c6270c0225ebc331b61d84869ba10266313860112f5e198cb2008a49401602327cf341855a6be483f74a3c6d598df4c93e2e84099f0e10695c5507e99ea6e0205cc16156a065b0e9870a7a7f23ff42d1673506363d52b8f7e29280a2a23d14cc6d8206b4b6fb4451233c27dd4cb4cd1951e71c704327077032a9df48af44c4cf3321ac21117fb34be2da3c6282b3d901ef2b04745d2d24f261193a851e69ba10267886b618c4c0224cc62e62cef46ebc52b84f7032d874c3853d088c018c5ec0d6a785a1ba1ac4147042199c7052150b58b43584086646086671c14906637e6ca2614f154d18bd90630953beb9f8cca653710a9e03f115cee43fa4124874109a82f310270227a02ddeeb088c04933961418655d78305a75f056203124d44cb7832af6a38e0a10a4bbdd61117fb2672c2862a8c14806d3b90fe904921d0430227a07e5a02a144510b98b3a788c5ca261d81861b09aa241c45fde084b3e09cf42fca9a4ce5850c36094186304615874390bce8f08a6805d120120156880cf0e79deeb161431281d1957b51c7050874c24ee44899c44601e056044f161431485ea82790cd54e06d3554dc040b98b0695402a4ce01e114d04186fcb0a19032d85247342127e861fea9b806d02e2936023234640b8e0a40e20eb894a1a89fd8cabfebdab484f17448402ad1c2033bdd61118092672c2862d56986f080bc21860e6c20a8101ef176d8be576503ae5280d77b2c28656461eaa2009e1d87cc0a1c8861787de187877441ec5f2bb281430c) (p77Rp32 9 1062 18 0x2531d54d00c0800e46616ab863ea417b682014aed 0x11944894c546d4a3d4be12cbac78601d1e2e393dd058d291199a84962865686d903bb0c221e81a1ac41a11555af2e320786b863205a84962a6212407207744508556671c14837e3e2d6094f0d2909ee32c482a1f199d4dc02f1ca8671bf465b24952c16241702870666d46205a84962a64f74199d4dc02f1ca1bf1f1109203903bbf35432f887964c82e7159c32bb4af1ca26f4f4903bbf350258e000938ceaf1ca3a431290b478b09eb1c003d5201200284ca17ddff40b5c2d8f08a6a67958c42efc2c28642ac29bfa3c584f58e0f4c804859800013bfe816b85b1e114d4cf2b1885df85850c85585376e8906d0b30163e52f1956c2dbbdd62c2a1544061896057709ee8da740f08a6a6795a156164c0258e004ee44be3aa8a48e5c29b31b61cee8f17d1e88474adf09fc0142bbbfe8987133cac6332029f0b0c9c28bbac29b9a3c5f481a11d2b7c27f01bb295000993bfe8987133cac6332029f0b0c9c28bbac298f8c16384d116b1ce064882c82532479c71e2302bb84f23b1530092e7815424512977777574f77919b108863338e0a41bf97063e632ef6a38e0a1302bb84f851795f85850c6696671111bf52b7c27e89871329cda019901478d7753a6784d2c2a0dd2670020c306ff34c3880a41aba8a553be9679e184849e00a06612fd06b46344c3899e6640510d5bec44600da)))))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 168 109 542 6 370=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zw zPay:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h60:(((zP+zd)%2)=0))(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h66:(((ze+zo)+(2*zyy))>=0))(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h70:input27 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h72:input35 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h75:input37 zP zd zf zy zyy zzd)(h76:input38 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h82:input44 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h84:input46 zP zR zd zg zg1 zl zo zphi)(h86:input47 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h90:((-((zx+zU)%2))<=zw))(h92:input54 zY zZ zg zw zx zyy)(h93:input55 zY zZ zg zw zx zyy)(h95:(((-(((zx+zY)+(zg-zyy))%2))<=zw)\/(((zU-zY)-((zg-zyy)%2))<=zw)))(h96:(((zR-zT)%32)=0))(h98:((zg1%4)=0))(h100:input56 zH zP zR zd zi zk zl zo zs zw)(h101:input57 zP zR zT za zb zd zi zk zl zs zw zz)(h102:input58 zP za zb zi zk zl zo zs zw zz)(h104:input59 zP zR za zb zd zi zk zl zs zw zz)(h106:input60 zH zP zR za zb zi zk zl zo zs zw zz)(h108:input61 zH zP zR za zb zd zi zk zl zo zs zw zz)(h109:input62 zH zP zR za zb zi zk zl zo zs zw zz)(h110:(((((((((((((14*zk)-(5*zl))-(19*zs))+(7*za))+(6*zd))+(3*zo))-(7*zz))+(49*zi))+(12*zP))-(8*zR))+(6*zH))+(8*zw))>=0))
 :0<=(((((((((((0+(3*zk))+((-1)*zl))+((-2)*zs))+(1*zd))+(1*zo))+(12*zi))+(3*zP))+((-2)*zR))+(2*zH))+(2*zT))+(2*zw)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zR-zT)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=((zg-zyy)/2)
 let zd30:ℤ:=(zY/2)
 let zd31:ℤ:=(((zx+zU)+(zR-zT))/2)
 let zd32:ℤ:=(((zx+zY)+(zg-zyy))/2)
 let zd33:ℤ:=((zR-zT)/32)
 let zd34:ℤ:=((zR-zT)/64)
 let zd35:ℤ:=(zg1/4)
 let zd36:ℤ:=(zzd/4)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 9 0 257 atI).symm clauses derDB thDB hot rpDB 168 109 542 6 370 cK (b 35 (b 17 (b 8 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (l zh)))) (b 12 (b 10 (b 9 (l zo) (l zy)) (b 11 (l ztheta) (l zg))) (b 14 (b 13 (l zk) (l zd2)) (b 15 (l zl) (b 16 (l zm3) (l zf)))))) (b 26 (b 21 (b 19 (b 18 (l zzd) (l zd)) (b 20 (l zQ) (l zg1))) (b 23 (b 22 (l zR) (l zm4)) (b 24 (l zpi) (b 25 (l zm5) (l zm6))))) (b 30 (b 28 (b 27 (l zT) (l zs)) (b 29 (l zm7) (l zm8))) (b 32 (b 31 (l zb) (l zm9)) (b 33 (l zm10) (b 34 (l zd11) (l zH))))))) (b 52 (b 43 (b 39 (b 37 (b 36 (l zm12) (l zd13)) (b 38 (l zyy) (l zx))) (b 41 (b 40 (l zY) (l zU)) (b 42 (l zZ) (l zd14)))) (b 47 (b 45 (b 44 (l zd15) (l zexc)) (b 46 (l zP) (l zd16))) (b 49 (b 48 (l zm17) (l zd18)) (b 50 (l zm19) (b 51 (l zd20) (l zd21)))))) (b 61 (b 56 (b 54 (b 53 (l zm22) (l zm23)) (b 55 (l zm24) (l zphi))) (b 58 (b 57 (l zm25) (l zd26)) (b 59 (l zw) (b 60 (l zd27) (l zd28))))) (b 65 (b 63 (b 62 (l zd29) (l zd30)) (b 64 (l zd31) (l zd32))) (b 67 (b 66 (l zd33) (l zd34)) (b 68 (l zPay) (b 69 (l zd35) (l zd36)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row20 h25
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row111 h74
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row106 h30
 ·exact row114 h25
 ·exact row17 za ze zi zm
 ·exact row16 za ze zi zm zo zyy
 ·exact row117 h67
 ·exact row18 za ze zi zm
 ·exact row22 zR zT zg1 zzd
 ·exact row107 h89
 ·exact row6 za ze zh zi zm
 ·exact row7 za ze zh zi zm
 ·exact row1 zT zf zpi zzd
 ·exact row118 h41
 ·exact row24 h48
 ·exact row14 h68
 ·exact row11 h52
 ·exact row12 h69
 ·exact row125 h43
 ·exact row21 h51
 ·exact row121 h75
 ·exact row126 h83
 ·exact row112 h70
 ·exact row122 h82
 ·change (-1)*zg1<0\/0<=zm10\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row3 h73
 ·exact row116 h79
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row213 h95
 ·exact row13 h53
 ·exact row115 h84
 ·exact row130 h80
 ·exact row129 h78
 ·exact row113 h30
 ·exact row132 zphi
 ·exact row120 h21
 ·exact row10 zm ztheta
 ·exact row159 h86
 ·exact row109 h72
 ·exact row173 h93
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row4 h57
 ·exact row110 h30
 ·exact row15 h49
 ·exact row9 h21
 ·exact row5 zm ztheta
 ·exact row127 h76
 ·exact row171 h92
 ·exact row8 za ze zi zm ztheta
 ·exact row108 h71
 ·exact row19 h30
 ·exact row23 h50
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row128 h88
 ·exact row131 h87
 ·exact row208 zP zd
 ·exact row50 h38
 ·exact row27 za ze zi zm
 ·exact row193 zh
 ·exact row194 zh
 ·exact row191 zR zT
 ·exact row190 zR zT
 ·change 0<=zg1+((-4)*zd35)\/False
  clear * -
  omega
 ·change 0<=(-1)*zg1+(4*zd35)\/False
  clear*-h98
  omega
 ·exact row174 zx
 ·change 0<=zg+((-1)*zyy+(zx+(zY+((-2)*zd32))))\/False
  clear * -
  omega
 ·exact row209 h60
 ·exact row92 h4
 ·exact row47 h8
 ·exact row42 za ze zh zi zm
 ·exact row52 h20
 ·exact row66 za ze zi zm zo zyy
 ·exact row63 za ze zi zm
 ·exact row26 za ze zi zm zo zyy
 ·exact row64 za ze zi
 ·exact row141 za ze zi zm
 ·exact row65 za ze zi zm
 ·exact row39 zm ztheta
 ·exact row28 zT zf zpi zzd
 ·exact row67 za ze zi
 ·exact row82 zR zT zg1 zzd
 ·exact row29 zT zf zpi zzd
 ·exact row41 za ze zh zi zm
 ·exact row43 za ze zh zi zm
 ·exact row30 h23
 ·exact row44 za ze zh zi zm
 ·exact row49 h23
 ·exact row48 h24
 ·exact row134 h36
 ·exact row146 h35
 ·exact row103 h65
 ·exact row72 h47
 ·exact row189 zg zyy
 ·exact row36 zm ztheta
 ·exact row74 h29
 ·exact row166 h66
 ·exact row176 h108
 ·exact row138 h58
 ·exact row53 zm ztheta
 ·exact row32 za ze zi zm ztheta
 ·exact row137 zphi
 ·exact row59 h46
 ·exact row31 za ze zi zm ztheta
 ·exact row204 h96
 ·exact row38 zm
 ·exact row55 h22
 ·exact row99 h44
 ·exact row97 h12
 ·exact row151 h77
 ·exact row182 zY
 ·exact row177 h109
 ·exact row214 zY zg zx zyy
 ·exact row40 h11
 ·exact row45 h9
 ·exact row46 zm ztheta
 ·change 0<=zm25\/False
  clear * -
  omega
 ·exact row139 h77
 ·exact row33 h13
 ·exact row54 h9
 ·exact row95 h10
 ·exact row96 zm
 ·exact row51 h3
 ·exact row56 h20
 ·exact row70 h0
 ·exact row58 za ze zi zm ztheta
 ·exact row57 h40
 ·exact row178 zx
 ·change 0<=49*zi+((-7)*zz+(7*za+(3*zo+(14*zk+((-5)*zl+(6*zd+((-8)*zR+((-19)*zs+(6*zH+(12*zP+(8*zw)))))))))))\/False
  clear*-h110
  omega
 ·exact row186 h100
 ·exact row77 h7
 ·exact row78 h8
 ·exact row79 h15
 ·exact row148 h17
 ·exact row61 h19
 ·exact row84 h28
 ·exact row68 h1
 ·exact row91 h2
 ·exact row147 h42
 ·exact row86 h45
 ·exact row87 h47
 ·exact row183 zg zyy
 ·exact row179 h101
 ·exact row140 za
 ·exact row37 h4
 ·exact row93 h6
 ·exact row136 h16
 ·exact row80 h18
 ·exact row81 h19
 ·exact row83 h26
 ·exact row94 h34
 ·exact row69 h37
 ·exact row98 h44
 ·exact row149 h59
 ·exact row150 h63
 ·exact row180 zU zx
 ·exact row181 h90
 ·exact row184 h104
 ·exact row71 h45
 ·exact row75 h46
 ·exact row185 h102
 ·exact row187 h106
 ·change 0<=(-1)+((-12)*zi+((-1)*zo+((-3)*zk+(zl+((-1)*zd+(2*zR+((-2)*zT+(2*zs+((-2)*zH+((-3)*zP+((-2)*zw)))))))))))\/False
  clear*-bad
  omega
 ·exact row88 h14
 ·exact row196 zR zT
end Extra76f8
namespace Extra76f9
private def atI :ℕ:=(_x0 (_x0 (_x0 _hU 858 0x3bc10e5f9ddbba250845dcbb8706775dbbb676aed1d9aed7640bc16a4c33ec981b2a00720ec75af65e40f9672ce5a4b496b02704208c10ad905c088110264e4418e68fd1f63d47baf04d4c141103d322c991422806e0340583501e0343d25d4c699533a6548e9b12280a086138270420f41042387813e10c2082e05c0480901602c0dc0e05603e0740d815304618c08130227bccf1f033a60cc29873e87d10b8390d87fcfe9fb3ea188330663e47c8071ac102180300650ce0500a1c03b26300f81d0367340a01410a20c4eb502a6f7dba21943e2244581800e024e39c501203c0480b0120dc1c83b0720fc1c88217c2f8030060140280700e1667b446008010060458890340700e00412e254bb963) 572 0x7580300201c0080300203c00803) 55 0x320640060040080700e004008030060040080f01e0040080300500603801801)
private def atoms:At:=p77Pick p77GAt 11 9 0 275 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 9 0 275 atI
private def clauses:DB:=(b 157 (b 141 (b 133 (b 129 (b 127 (p77PickU 10 7 0 127 0x1a84502a0b1a445870779e047072189244b1e4699da771b66e05a2f96e2f06a4893a2c868739d0759d86f8220f932279087a852428247980614008030f61505c4a8ae121b26c126701284d01c0e9aa0c89c280182893c3e0b0411e8310c64411205064198d00e0020581a10034419ee348d8369c62b0040280e0783c1287c290d45a16c749d40a0aa3382009800328d6371e27b0361f9a0689c8731f0201ca) (b 128 (l 0x5795c02) (l 0x6599402))) (b 131 (b 130 (l 0x6799c02) (l 0x3308202)) (b 132 (l 0x4088a02) (l 0x5695802)))) (b 137 (b 135 (b 134 (l 0x2408b02) (l 0x22c8d02)) (b 136 (l 0x3a0e602) (l 0x1104202))) (b 139 (b 138 (l 0x1384c02) (l 0x3b0ea02)) (b 140 (l 0x3c0ee02) (l 0x6499002))))) (b 149 (b 145 (b 143 (b 142 (l 0x6699802) (l 0x5d97402)) (b 144 (l 0x3208202) (l 0x5194402))) (b 147 (b 146 (l 0x6298802) (l 0x2308a02)) (b 148 (l 0x5e97802) (l 0x390e202)))) (b 153 (b 151 (b 150 (l 0x5294802) (l 0x2108202)) (b 152 (l 0x2188202) (l 0x5081002))) (b 155 (b 154 (l 0x1805e02) (l 0x1605602)) (b 156 (l 0xc02e02) (l 0x982480303)))))) (b 173 (b 165 (b 161 (b 159 (b 158 (l 0x308c002) (l 0x4390c02)) (b 160 (l 0x5013e02) (l 0x942480303))) (b 163 (b 162 (l 0x4c12e02) (l 0x711c202)) (b 164 (l 0x20c8502) (l 0x2208302)))) (b 169 (b 167 (b 166 (l 0x962480303) (l 0x380de02)) (b 168 (l 0x6d1ae02) (l 0x5896002))) (b 171 (b 170 (l 0x5394c02) (l 0x5595402)) (b 172 (l 0x5c97002) (l 0x5495002))))) (b 181 (b 177 (b 175 (b 174 (l 0x3d0f202) (l 0x1b86c02)) (b 176 (l 0x5f97c02) (l 0x6098002))) (b 179 (b 178 (l 0x1e87802) (l 0x9a2480303)) (b 180 (l 0x2388a02) (l 0x6b9ac02)))) (b 185 (b 183 (b 182 (l 0x1184202) (l 0x4e13602)) (b 184 (l 0x1d87402) (l 0x5996402))) (b 187 (b 186 (l 0x6f1ba02) (l 0x4691802)) (b 188 (l 0x6398c02) (l 0x6198402)))))))
private def derDB :DB:=let p:=p77Cl32 10 1023;(b 765 (b 477 (b 317 (b 253 (b 221 (p 189 32 0xcf160e1c01536b4380f9cd437288dc9870b297bf86a2135b86ec84a370e1471e191c8eaf0d00a9d7bf88a165f0c94c6e1904edc3201b5e4d0e4084430dc467c3640c63290e30041484587500a210e4e4ca786813525021c9a89c2336538466a8708c889844acb708cd88e11bb04428562b8466bb708cce4e11a9c1c2357d7846) (p 221 32 0x101d7c33039bfe1a07526a1ba8efc3203b13e1a208eefb1bfc54072c5dbe1aa8a5dfe1a98eec325b7ca6a2a6fe18ecebd2f1c7e55c6e3a8cb504660424440f5468161ffd63af8a61e3a59b870080240011a1e03b234025a56534a8f06341e107578680c19fa1ff88609516955125410d01c00592e1f1541085c3c3404a60444175c580c213e8d3c4303ae3e1a18e2c3253338647237bc340e9cdc371e4afe8881fd40864a133e5b0301bfc3309c3864)) (b 285 (p 253 32 0x5676890112071be8e6e241980c3252c386440a1b6189c97cf0d09aeae20b27f8cc0e978f86a36973f86adc613c34185886860382c58f008935f8ea27f855f4a4a1e25440382bdfa425e14c382286020630aa2157886085da0808c0fc8174080900a133a03e2ae310900be4380031001c34390229c7fbb38ac0981f8648a28b7f89a9c1df782d827b079889fe040c108c8585669c6970273836eac923f9e66a70e1fa0096c084613fcc0288bf1976c918aad00d821ca06578667c523c3405be8c82ea8b008aff8647b17ef86a) (p 285 32 0xad11de2201384377f04955b8496053de2180c485a808a45090198569e1c8370180b0624051c61d2774522c29267e36fdf308ea0db0c0c9a8edb418f02538b101c8be2102927a40e210319d865e2102ab02fe0224024105d3439060122040448787169b88e40b161141a0034115314d65a98fe58ad8218e9ca2b2632d02c160c482a5919e220080a784c274c680640dd062c4839c180093a2e47704f46509da1c0c6804845c05446c07547807ccafc0c4700a83be612f8923e380d787ffd8a6224f8cbac9db2818b36957bba20419f9e1c2c31a641830e0c5a8e093dfe70106482190a1d5a186ecd70618fc133c43046a0bad8720e00402c5890))) (b 381 (b 349 (p 317 32 0xb079a3c0f2338f182a82eaf58a1faca83e8e5ee48a98618638628acb02abae190209e590722402abae190264a2e4ed162c128989f11092fcd07058b160103a87436c41162538f1c420d18bc32042a684c274c5801f66490e41a182c0281148b2a457c41f10ca34487888c606513912101029a439054d40c9fc94d5f8ea4814ac88a89009137e27c4678c808b82215e1381888f018c0175a0e41be0e0a811207c137c2408fe340aaade0f1624032aa61903640a2316240468a4bf114f9286a02240660bab8720dd858245090) (p 349 32 0xbaff26b8b1eb92032e44296e0d03fb237b03f91e7915f9460f507a0c94a68c0d725c1924fdf867379de1cfc229fc66a825e7f03cc0811a5e4812b04b705dc04cc0c002a1c78055cf8423190a40e7e19bcfd09ea08fff8641fe0a6e8b6d62d6f98c0f90235adf1e1c0b78a547a502738a8b7a68a903e28f8e80923a0c081de5dff024e8b92dc1860c08b7a6428702dc38992cc19ee0b57cb228f14c1bf1418b7a4c285067c1d6050c0810225270c445f935efc540427d853f0a5a5efe940f443f976d1a52506d397f3da2045fc10c70be4410ce62cefcae2b2f5610f7e3a9ca382140d667f8547714c5e5ac4a724b8e6cb02062ce4151a01cecc1530e2b824c20f9cb8c85041f411e29a0374bace6c52680c36f82201448b5274b71cf40af5f11418447c76710c13bd2bbfc45046628500754584981189c890099623b0e80b58d0)) (b 413 (p 381 32 0x6cf8248a2aa08691bdf8609e1828352023a03408a192e2a440aa0ae69e6be2902486844085aa044850a5408324fd3919fc29ce094808580a281cba9be9300903f964e70bbb12781639611f34df9730c365f11ff0401abf0531d401b05104104f1c30d76981441c43ac34489fd5747343047dfcf607a83dbf5a9d0224b8529cb1fff0dfe4ee0107053b5cf5c13d83190701c9d716016c043271f880970a4b82320e0393ae2c0a520fe113734184250853f228e2afdbb4d41f00bc8511c1b207985020de808075196e5a680849bd384808b9104990e06ded120598f20ff832dc123fb08c196a418736d40f9260618f526b832692068a2a0e062e4402471e5b884be421e0cf2cc1a60588182046a5161609d125419ee280cf808186171ec7819301811864a3b1f6c79925c12c10e652320ff0672583421d1fc320455fcd3df1c1e453434473c10cf60519f81e3ca427173f21b43929ea0be0160ac13e787e48086182aa0c09408318b18248ac8edfbe01608a82c3865082887fc218e18a2bcc) (b 445 (p 413 32 0x3aff5020fffa001c3b28d6109e6351470dc67f84690cfe3e84a506581663d9a7160c48d2df9a8139c3640f2c56e5b718c1c80d2a711c1087e10897f694625fc99f95c0d966d29c7751434180e5e4d1241021e186e0878492cfc390838f00dd8d838f8900c89c041899e1c770e9c6428872088def91e11b844ff4295c4d54414028bf8f020c7521ea4a71cc2687805c4c41c7814107726f0cb85d04a63c032ce160dc0468040816f25081163c092e3835ca8e009ec64e1c710f877c924925a460984d0f00b89881819101ce81a38d84888d008065a49e8493888f04b6ffca2c2230320181c6743833a4387b726852083130c3704213eca11fc292e491fbd3d0bdc80873f196614bc697146a53c3304174117ff0490f5c487fe94410ce60417410f5941245155041399503002cc1345f573c15dc60c2f099ff20b7978c3df8c3108def1a6a0820c62c609ec9f18648a2887f9e40578a08a5ee28a88249a18a2c2c) (p 445 32 0x6f0d585c10417471411c633d0c1e415195be110ff140b0105d11a2670405250c6414606f8c20091459c5004efc44c81fcc0d0606a4c1ff20fc41f613bdc0ff020bcd54f4049018e0449b063d182b0040827851ff41cd229588f1e100418400983021c0813b0c083122c4a13ecb8370c4250887fe8cfd109ff01c671857fb9c3ff857f18c2f08dd5140ae7e70b39213f3a3624f0a7903fb28986692bc6be12f231820739b0be4081820418ea4741973dc34679220fa68107be057a698290abfd218318648a2d0c022920820a678f2ed33ecb2a210f88a887f640f90a093e26ec10023f86be6b21a70fe270b883f8b3ae0a228659ac08f082086282e83cec00b1847b02bfe2cfe2c2ab0202843f3170f29ff3a94a085d6241e83c3cb2e1b9c28316738202022b46187f680a4402320e034bea0a340633f2379621836de2913f82490c16083e90007ffbed8a93020826aa2c60922b2487189ff9668a48369c507d86d8a18e18a0870b0a0418c58c124b3c7afe02c11413571c71808c10c94040dd3c3145898170c55f8c6f98cb7f949b08be11a4a10847f5d4ec28205a081e252cd6a7c089026e4b50683875a064a4e24021931be230374ec32fe06798bbfc8de1143faa856988ce33842109dd50493fdb3c11d20425d50650630cf6050eb0e04283976428f024c90402380351a6408102258707357976107ffd000e1d9429184212cc6ba8218eb823c609708a1af9b22afe0d609c00a088012b8a18278609a18a1c8c))))) (b 605 (b 541 (b 509 (p 477 32 0x19cbf9edd2582fba0003bab962863869b02b8208a6dfe9b78cae8000a1004d63ae9b020c28902cc0fd7a0499716b62813204ca4e09b7f86aa70a21830b600028413ad82ba6c0abc2341975bf5081d654b7055c7120b21f2a4ea83d254c704716bf109dfc14c37eba5d6db3583b157d3217f5421f15297cd404089277cfa2750c0000a08001765d071409502bc09620bfa220940c3020c382a40d27040cb0234683217f8d4fccba131c1088ff0981f0ebe308c6a209ffac145414b0001420332572181143155107f2c30475fdf3456c7f0016da43145598103b47cd72b418a0815fb0206b8a58fc47f96219843d0cde32ffa33d41657c5483ef14c325015f7c5ef13c050521c102e534d7004052064b822893fc219f183c96d240c870854a08fd86bacc28386041a56324d398a280b10a5c1a0e1eb06241e832000910284084519caa0e0a8a7e7017794be2e237d0998819f583eb22b02e58449f8e671883f29425ff4333847522826200024fc610abec1c0a4a9cb9f80cc838f8f00a82b9a79af8a40a5cb9f80a1aa838f9100894204e81d4000830aa02542653b8106938325683cafc080854c0873e6383d4193253fa60c107c36e04b705836d4a11fc3539da39c468014a21fde7284222fea11a6a50bc2778ca30d2a) (p 509 32 0x529fda9442efa1740910fc43bf41011105090147831a011cfe40fd6030bef58c24816a0903f8a32295338dbf9e294c18c8380cf8c080094d593008008940cf120f3d53e26b812c40f7040db0f140b93e0c10a7a3c4c5060499d49cb90bc220408f0b1c0b2010c87fe5c18d260ce71c18194109cff088fb0214d8531c1510fc4c0f0a3c22f0b313fc413f13333b49010953f100e91b7f321410b3c2851e0c7a3038301702140893e047832e041aeeb853338f5fd045008fe908dc357e104547036c6832f36e891014088f60c09ee2823ea8202b07de027a3224020e024646024b349a1f00025c0320955f02467f85f75bc8337c66820a18a1a7d1814a0c8cfe3029b2f240d73dc12890dfbefd42186bfd74062417410450eb15b0436587252f34c03bf047928c192434420479ec25e459e488fce100ce41be4d614f341be5b2608024a0c60b063e3d7e227e19420eb822824b70829b0c1c230ff0864823a502400798289a382fa6c395cd8b0820fb938112041830e0cf70462dfc3b190bf1a43a912bf18c63414103ef08280cc0a7320c196e08447f856b087eb489bf4586909f3d3917f4d418002307fe30cfe21fc4dfa2c2517a52c6610c7ed2d42319c6b7940822a20922de59ec9e78421a1c6f8450a0c22b462a088012bb629618e1cec)) (b 573 (p 541 32 0x76635e2e707b80faa04e5106460bee1c0204fa6cc1c4fb0a4382060c35e25402060d2a72dc12ac9490d390131271126011cbf0ccdfd70410ced01f4534339ab894ff18fef0843d285b2088233fe234967221e5923fe2021eacf8208c539ae095629fc91fab0f68b4117c03177e7895158cb665f66df18c114b41811607791020020180007ad0682d2751c7022c09b5f98c983e5490100071832e8b8a10d46af812311b009045f4860117de35fea30aca08f660258115c1b6f159d8026f10d00a2031d5e0015ffa5460d66c98fc2e03ac06d25357418c34181a89afc2e1854507820bf29812c7fcf064c0970aabb17065b8602005403b028acd42e4c0232fe2870b61867c62cbcba092ea0c6cc02158a196091130a041816e38008008015d55c93a04095c40a51812151850288101ce3c2a6e3d07aa697f45130638fe28a5b027c098dfe20b00014f70a5382155019e2418fffc38f361c1814820c02ba9382cb7e0139c22b02234919fc50b1a1538941a8b98e0ca0ba08628a3ffa75fe18e18e19cc084e7f830578427f872918dbf1acf504051c044c0e1d541298980410f9204a5fefca00021c0870839f81228c2a6e0a00108fe3097e11cc81fae770c5f13944ffc7235b0a) (p 573 32 0x1f7f00a2fc33c17cb3c43400e11f315b498125d648dff53c76c114352c145ffcf604201469409362f4a9e050c0931a3c0eb49cdbc1d001c59c5ffcbba60c14c3ffd15c124f15561f2748a3f25ff240dff0900bcdd711a2a08024a0ee1a63dfe9001853d845fe7b07d47f7162498f92018512dc11a39414610d428bfcc43ff50cd604225e96004125ad191065b8224a282e8218e390bfbc90e929082983b877accd808e80f5869801399100907f19fe250c26fe0a7386c248e8477c692838409dc40043a42c4a1c020c081020c2db06a3820ca089bf8a1d0011d6282149c1260a6f922a2bb020820897f8b18a1825ffe0006865b015b0868821aec082082fea6943fae182e8802239a78348eba218a2b2c1452c3569049257f6cf0438468811aff1cd5181fd193bab120148314e8fec06734b9c5043ffc704314549819093f08ca926feb39ce180927083ff2893f1e5e5614b2f2c2d17a201d308544e506180030a041a6e79856f9496fe0af084218a423097e1ffc1fff46a28f20c051e04e85a215c8820638350a0ba094df885f8a19608673c0e3ca2c1818a04b9fe5cb80701340316638200318728219e52feb8290448279c5087f921be196c305bd52c41fc74924802aa0078811800c3ac305b61810f7137f0854853c16000c524150884114088334f3436d8340bf123f0d10ced01ac13c534339810018c3141a4d10ff12bf4970570c52417690578490432db6008297228650828f00831920d26c510648783c786c50e82c868828ac0062860bcc))) (b 669 (b 637 (p 605 32 0x1592680cd22482294c14021f34580a489c018278482c860860aaa31e0840e3780f0f06d495a025881ce0b501477108828d00c3878460825452ff367410501c40d32e6382948fdfb200d26825f917f2d41138e140501d31a01127e30dbe0cbc232fde118dcc19ea2e3805b964c7f63a088ff8649e0867b020dfc099c20203402061cdce0c5070524a90180cd76421803d104132bf1e88c79c77fc53d8d0a0df0542fa843f00bdf08535394104a5fc49fd10430ba3529011fd4c341818e0548907a0c0028051a70607e9ee19529b90d836f8d009f9e06b79ccd8e8082877402899c4e84829300a59e11f89be2e15f8988b8a529e838265dec69f8463492062828e7e89847ee4efa90808ce5285611fe7200c63f8ee728279fc82c7e4267eb000ca52d4111fc49fa600bb5077c2bf0f7e54a844417f135905a8d3fc90800831855fc3847cc905541811307fc35f273f882c4d4c17f759e81305fd421f506fcc54e460400211fc612fc29488ff127f2044a30f5ee507ff1ac440a42338ce3854034eb254fe34428308f3ea0a60820927962acc1950180808ae9b480b593009408ed8ecaa3e23afe6821c708ea831921920960b22b6c) (p 637 32 0x1e84802bc2407f8f441a12045f18f3f2a8a08bbe07f923e676220afc9907e2b6a2226aaa1a0811b0635b9b091ca0303951953dc19e1d68bb08078422205a7fa6b8b143adc880784340c383024c6d90204fa4e0a0827843963a9a794408eaf7e1a023da58b1fead10ff822c25302a9e811be100f46fc0b12a0408908282a4e0dce8f96740bfe3bfc231b803294f50435e304154affc08b5157fa413c32d0685f05d0421ebfe473411cd3479fb7e1498b920568507ac2bc04001352e105016224ba6e1cd0a341a52c40770725786e90957f214142cc08f001a6859254a70d49fe9e0cd062b8350c3fab6b618e8aa2827de00ea038c6aa8c785120d0803935fa512141c3021c1a9020d3704524310ff113f5959573c2a028833450415d462e44cfc62f7e9621cf2a0c3f086634141f010d71c5243207f7510dd46020bf418194105329bf9b19c53fc19cb60e3c0968404804154128bf0993e320ff06114c60780902b490e887838b3e54901043fff41c554fc88fe1038c200409992064901415070463f321e386988060122ffa9026c19ee0d1180d85ac80c38880819500e855fa4248fd183b433f890310401117e10fe255541063a4124d197f7c21501cd045a4128c1004c1b610c70cb7580c748246debe40879228fb140928831968824960865bac)) (b 701 (p 669 32 0x7022841cb385818b06040bd2be41a0e28100000933644783971408136e7ea0e0ce0274a2fe98399492ca80560cd7078141fd3073b342ab1204290206b8350a0ba0ae5c2489bfb219e0bf00ce8228b28a8a0606db5a0aa8520ba0b402e1ca088df8823c22fe487ad2b8ac336191a502744850a0f3802c040831e0658303f55704e80abe22fd23c7d4410bf590440ffc27359a709c2f2b2a1fbcab4c8502046820e28581aa2ce990605370c5ef98246fc7938002e7c023fdf37950504301ee65884007438d24080818605ba2e68421fc46c23be1484cc1849f108ff89d2f1a8a3921fc619f18810208249e1e6682c82b8ea30237fc3b186bf09c47888210e445f842f08fe11aca0b2477fb0abf961300ca0e20ce0861a20869b02477ff2bb8202681e90fdf8a63061b8d4667c5505726a1417412f37418d519620034302634b18634586975e60d02e5847d8ebc0615f21df30c11851d8102573815a6116702040a1525c2a6e1d1877fc67efc210a495050402523647379dcfe41d4123ff0cb49859ec4283723c08104448038606b9f0e0c08906142aee0835a2ebb5031c1c572538246f13577468e14041810aa749d065d17079035b6a80b16496012e8449139c10476e904b2c65fdf2100920615cb1844414c1e4945a6031920d65da3afe7c300c3aa08a2c219000a08a09e18a2bac18ff4c68f4014bc0ff04bc0c4bf17133335003b61030980f83203fd2067c1b3520470a0a7b821e8423a8463203f0a843f184611fc625fc650d8434b4a08027d8c25f8480a8427f91dfd0c33598022fd2398d234b8a) (b 733 (p 701 32 0x103036a3c2204a13926017c1200145437f0d72581010f019f1f0034ab220132070834a05ea1ac31781223c48b268b82041f21187a1484a368723dfc330843f083e6d8469408612fca31ce35d461796b42838aa02042c1e683029000b4e0c39759eb127cdea51545c29f1704bc0c45f531d336a136d1704314c8025019f0329052a01131c025510c4bfe764f66534f0770d9554606abc0c063fc278f1593c14dd071e516046042d1c3835a577871a9c7c43414b85062d479c6837e037867f14fe59844e0dca7aa2387c9599c25337e428210af237843dfac4ffc4e119e2828234fc234b72509c91f94335c4f5066190f34248161408c140408b713128e140c0aae086227fe021927ba0e208b3f8e0822860d60a8c1a91f98abf0dc2100061b40d51416410459c660732085ff08d6307c98816a0ba0204aad57355835e1c5d50abc1a0e38cf2f8128163e2afee4304a12c4a82869c023b444c0f3e040830205c0221e3f8034fe5a40078ca092d9ac0a7bfcf782c82000182b206302a029f02752fc4c1d5912b6c800061c1a4e48a3ec010e008c7cd10fcc011764093260c48155c1db8944e1c82043c30dc142bf9284e13fc4af826b384a3096a549418ac013ec612fda21fc4df8acf2842dfbde22fda15872569400b6a32842bf962f1dc4dff5e28fca177c054d4a178ca11bca) (p 733 32 0x14910907b961f020ca0e0b4c9930283822899f999f98c478823c66aa6302397c61ffc646fc3520a9f0c43318d2f2a4a0802cb4b3fe04189ae0c06c6614d70e16470483fd9222a411c7fe4c605380e445448041c8ac0c4111fc29494a4393026b8241de46ae2d25b921c9460800b16e184293699829302825c5000e41505734f35f14819004e810d600890a1708106672c141c1001a928ea5cfc3ff84697853f08c35494d9512bc201545bf111104fe83ef1390b7cc17f335650371461ff477137e2d0d63701ef0cda2bfcfd59412402679a40fec09e598223fc73a8cfd08e7f084210c433f877fc9c63baca0d1820de810626e120150081461418b45c3e8469f8e632a7f4e05627fc3309ea0c706a41c52605fcfa6043892a7387d419306b6ab90050381179cd7047123fc5b1ae64685141a8811a9c09ee0846dfbc3df842ecd061cb4a9389bf0842319cfd0b4a085e12ebe0201210ffe22fc3719cfb1a4a3c20381921820ca2cfe0c249278a83063ffe1a619a08061f10802c1921822eca76183b86cb120ff0008e2da2af2c7b207fa7192f8240028a86fe1ae4b0208618d5ff91083933ff2530a08218608bbf8465f38e4cffc9ac09816f682090fff6292c0820be0822ae1a659f49a10040028b28500648632fe08649209aa8e7862821cec)))))) (b 1053 (b 893 (b 829 (b 797 (p 765 32 0x14048842d3f5396e52824806b022064f26949706124b3495fe96c7604a2ffd8c4b36309bd375d31816642f8880bb9b8086c28b01f0f012f614f81260cc96e8497878710c114921905d5161409e05e81f96ba33e8d79642809be78781410d01bf81229c8900e8a084241c8b0ae6c7c38e6c1890214ba460140bf0e2c2a6ed70199071f16010ac045c6800f0c59ff50430437c11c41c2d4f1f705a60d16f4d15207c51f1d0108e19ff04d6432cd04f0864c10693c707310ad691dd05c60e1c000208297c04145c9805c7143e00ad251a46719c60ffc46d204277c26fb2a11a5ede8730a864284a20839107c628243fefae58a0b6192c820e62b4c180f5290d48008d00a81926820e5e0e1889f9790a0869ae08040a2f74aed3038b8425efc31197e148c3f1a6611a0a4b00205983207f810724080f07c39f3dc5019a5e291d16010444fc99ff21410da48f17bf433981384dbf88801f3e1afdb51bc210a5050467fa47318a1f217bf0c423184f10852504a480274086333f8706f768f0a6b8602b602022b32066a2207825c02a1260718a183300bd620fe08739e38a3ffe28a09e0926862860bec) (p 797 32 0xd37ce22fde515429630693ba2900f102e090ae335777788a160270a45788c939a4b87ba07fc571631f5a89c8b0863e9a7bfdc8aeb8dd808b2dc671644f62186291fd8860a6b40644818b0840fc4ebe298a88af0ede2183352bb7888091e45dbe2282291a260ba62c03e6030175c583e998206c20b0cd010b231201337247c440506ff734835e2b8d0361ce849fc680617bc90e44306d03948dc0458013d1c89bf8b00090c63ff708cac5acd21035858e48bb044de2be0a61b27300580ffd137c43ff1afcdcdc44433f56a153047c46bf69010076e5ae14431c43fc90434900cd1e31c518c2c6dfc32db6064517c4df846e61d69286df505310ed290e41ffaea491a26fc210fe233887f786045b4e30843f4866b0bc3b49c6f585a34caa)) (b 861 (p 829 32 0x37a92f88808185b282441f8d02856167c932bc231842b02a64505df054bb1a62da86417ca5fcca9f004c790c30bfe1df5314d41679e0420a0c0870f6ca7040b4a6f1101bd02c214df19459ffe0529a2830aa1182dfe092d8283023dbab248fe7b4397e982492e9ac0db84391585810641809300888082c78382a79d9101bd9b810641808d00ad6a664060c401261e6b9293a73824004a929c1f8c910c088c7ffe9008ca0bcd2f5105010f1b052601548cfd20517c6617479411852339c6cc1c0f84585893a2f7e3203888790d9e2203cc102204d82c0254aedaf1142c00f0c579f8aa000c5f9020d193762c144122410e3e8b8e075424aa027634024008736de1ad3e209900684dc3121dea4e0903205f8e59faa5a13486b9ac195150007c4880d00a545150298eb00098284a6bf9101b7580400f38b00d0279719e58a4) (p 861 32 0xcdcfdf655be3bc927b2d9496e42782a04563c02887e806782c26d4a2da1205a27b03985b1ae64a982608b917fcb70fe9c3f8218e94c2ae096c0018c39412c584312ff65d3eda755456c32d66058a8ce4a1890a3459129c00483c7299055624994ed1431392dfa04d9f92a4548fb0027038496067016624881063b8a4ffedaa086c8a7484d269f500ea66ae9b025c022f8880a78586c1808713018d93006ba7890453ff040d7912e140c7227b82627ac64e28c3d01dc41f4b3055c2c1e0c0838a40c649819d7900d010300b5910a4f54906314ff13bf2132434c638b1804c458505d8470c12dd604a9342c0ebce421e088450021a1b020c7770034407e0be18ec60702830ee8151d684c96e2d604000381c5c68b809301899a0c64868a4094f84c088e0810a15767f8547702818445b510828f00234c1011d811a02b00121c233390194004d519cdedb78149b8ce))) (b 957 (b 925 (p 893 32 0x4ab87e32013a8e3c0ea628667e5a01163c02e64115a58118743dd472dcbbd35750f01851a033b275902320086028226015e9c599d248a17249c308751ce75d0e0c18b620e510066d68f526a320e475e0e8c120ba0a0e231a9a1d18443003a2c384cbe1126370891db844110c2752210503695ad18da88a70a7c193061c1850a8b818e90470c71e7f04331951dbc344114513ff0c905860c18c90466fc9b052410e55dd1459c6ffc31c15581984e5f9dd01941d0caf941eec58b620831d2c40e70531a42e2c045806b812e82cf058340c8c9814a92e1c641c1ce03a0404a804375b5e4afdadc92a0ed118500c103040818e040bf822cd9935c12b3fd86c040f3120c2930e7409ae164c1041a0c1d749a8f832e6bad9116346920a6838e8cecc70b5ff2e83900917dfaa382d98c00597f9ba82038498a1029c106577f9a64aaf1f0c4a51c2829ae) (p 925 32 0x2cf25ff11ff205a91f9029b107a09992da173121c704ad0899461607e80e0c40a581004ecde4631c7060c5b1d0026303518a7051e0fe423e3c1a2c053860938582a67063402ba0a332656361c11064c2302e4cfc19040cbc01110c0a0878042784982f10518418803fff90e0105f214db3460a0398442741030083f6c47814d7877052d0a780978581590d7a1bc43054c0c04d401e0003e089844ea0f8c98449040eca48384410c9e64c4804954cedd43e1c68140aba6098c06a2800308ce71ae191c12994f15ca628667e5a01163c038d62b3b236b2c62713d08ff9cc047239931201c66568504cc89454ba1c731c1d741402b15febc867f10be59e25e190c308882fa4a)) (b 989 (p 957 32 0xdbf8a822407c38f0ed0019065c0c82226626a7242c060e7aae170614ac3c139308872113653ebf158517f066c0bb82b87330e06298e0e3325419902f4e97661c287771cf7021e0470714cf016089561207646e630c22b863da1925ac4d71de5192db69212111386126b0009561e014d0811329900601e0d0ade0a0eb42ad02202c37fcdb261c07240c1a65a2ceb5c570406ea041a3068c84d729c5802a0ef32b4411679d86125cf0e2103042289b1b0905242a70a0301bb1331e24911463d2d0206b8f00541403fa06f7e38ae18015e5b827e14c806e910198e73822ee850a4fe1604498880bec81ce) (b 1021 (p 989 32 0x99be763665f8e80a80e82be62a11fa837e6e222377bc1b8a888827ed836fc0660bf88889ec8833ea2e222a27ba1370c98405df8b46d4d8d0f1c89ceb999e90731b00ee182d501a783359d239103a5a33a9680458d05e11f0474890097c90500955f86985c057de7905f94c0b15614cc876005a9e71cb795e2300fc4481c29d0300800d8783e2c98153c2c7f24483e189f0907884200e3695043c2b730281c5052e3f61ab437012e0d28be60701ab5af40700aee566070e2060114cd0a0b9c230100119a434f2207fded89311c114a9006f1316013abdc482ed493c8e4b8f4c0db2f25dc71dc1920601a00320cb81904143c0e440609807806e8b1ee88c802558880aaf01ae) (p 1021 32 0x191f818448144d609c75d1b997f0a561a01e301e5b300ce1aed78c9d03458d02e83650601256f14143e80c872c04cd04243a4183eb0f297f992408d8eb8bca70c79fe22434c90eff81714c0ae04c8890f16872e97130802a1ff048101b0418d0ac9818428cb0b0bbd730e78d0459db1be53a3f40c03f210dd042427f2f042db005f1dcbf9670f20014d111e11f71602014c12841e07632bb23be2b8b62e794bf4024fbb4107e52202043001d222c9727010412038b17c880403a908c20b00d628bf84068d88415e8814ea28320a10601838da5410f0b8643b1073c1000e0cbb11e2096f41c2e128ad865c21895f8818e1ae8a209640025408a23fe8b6c))))) (b 1181 (b 1117 (b 1085 (p 1053 32 0x34fb6c1090093a6f91038ca805625eb1321203f758a1a1151920a0347bfd008fe68ae0d341308707e08300c603199c8d0603491100d2260e29000f8d059811fcd35d3070b365b588b1a07677248b5b84678d4a02322d320158875e1c1c23242ea8c9090e949966308906af0b668707b28a9882861d96669100caaf90a61d2b8d0195b80e7048e26e3902341090cac0b3ea02b14e287a6910b648b01950684a119d303b3ac538294b804259a2c0271c014ac241287019ce062480125010f4f0373c939220e32c05d22400f2d9804704bb36300725d0b8834cd1612ff844) (p 1085 32 0x588a0a01ef8a0a03284d1ee412013d464c01c9662828059d609c77019254d1c53921e0332877f0591c6766af74095741d95725c3eb560a0fe00601bd3186111c30577f001025c9321c3ea45d31c02b838c68479d9400115c9706c4040072553468047991e340807808fd26a2669aec91e8414823305c333e08fabc1e2c58351d4a9c380cd8490702ae500f22a208b17e1141c3a4180490655011581e2878045dfd660bc44468301bb1ca68e81aac58f02ddadc9fabc233848594243610618dc4135cc7046690e1d4cd3a6d1126226b9ae)) (b 1149 (p 1117 32 0x332eae688205438d53342813a446a0e0c628b3010e619ed83d9a0e4287e28278249a18a182d322db24142635b083b89d471dd1e28320a61680619134e0c075ca09434bc8e34132758649e2403987610a54e2c029102021eda334e3c0232026600c94e34021c1c44c5c61846ee394e292289b20c50b0aa9538504ff04290a490b04c50300acc50500a8c9050280d64a16c90b0084b9840a919e418f07f40300aed77407004dd128412019004e40e071c382471371482417801c0352ee042681163428db39038450301e50c014ad4332b072) (p 1149 32 0xe40618d9a14030f1a3003956a198d01c429c684688577c3825bd1208e40410022c8805e78fca438083f8ea080051c2d2e89420f0580c208481892516f0f8312016c03b0034b931a05b60d840e070f6002228214e3c2403450037c581366850fa832c30605a3444ac1120e6124a829a5a1f0644282430c383a00096609088390295a9141480861081e0858151d30ec020c5806184190d13c582c24f9fcd5e44208781cc203ae8722867fbec6b11fe5441e5386ff137e7e8c2b6a8a0e823f943980043f8c3df8472a342d08c03f7ca17852d194617d4391055c71220828592e396e08ce6beb2c19e2390e))) (b 1245 (b 1213 (p 1181 32 0x264200d4dd183406b94c0c9a1d18341f0016e304834d50a28381c6f3028c5b5e22838102202b7c50b13918844bc450b01b0ee9985e480ee9306150be24a18a7020e050278ee34035df28e1641089c674261a01036fe8b0a15cd02f1e1ce2e23aa19ac083192f824e766ac0a382386918c3400008218208608618ab86e961972b02e46456a2869d5a903178a44d7163c5248385ad7947825699790e9c0a0e3f9aec258658643fe5b09c3ee2538502042062fb4c70e00a861b423a44240e3ada440d50c0e3cca0868050440b110876914812e28303082c400309ba0118818e0d66c432fe2d8c18dfbe206312851298e480a44d76ac5b92fd3602494da3b8f2cd81401b2b3038047807eb178a40921abe8e20458d0) (p 1213 32 0x6a09c46b78eb68f179f809a99330580731108e201907840c921e625542b21cf620444f00543c4492127444671808c274880b0fe201977380cb7f40c031c854c20241e347e27242402ed6d9b4683ac2249894e0a922c12010b8590e60144cac4e98680e605809697070447805c8c55c081440096a2c98417042ff104e58e02a6f94e5a37c31e0e756917c73067e5111260ae1a42607d30d980d00ab913010c120b1367640b712e7a04589041d8511284160db18140222c9061c3280ca0e100a412505ad1b4108711022028794a2dee869ec588dcaa0d48438adfa8c04c15d19e2c3934a2c70920bf9ae)) (b 1277 (p 1245 32 0xe8060cb0414330187b3b0900290f880f00c45de100e5d44eb910e0db816056dfe0a13b202b8280e3729434045c3c030c4e8a4a9e0c8a98441fe2ebfb6002ea03b22672820a30c20341f2b7305209c81b3a6c5080d01801908c998db8d0b93981ef823a40770408a255a40424fd34880e242da42c24d930786da685859a8d81171105734ce5a47c80ee876708d4cc9061c31a0c830306430b07002c58945c1022058936408b121155cd32c520e4662314e89020513785c101e01293d005905106400832601687200e61201290b03851b4f0b07832612576852) (b 1309 (p 1277 32 0x5f019046f96583807b40a4282fd0d0c92cca4f86892080071dbfa431cb0f08e9cdc1482eb09d02cc67439b8972849e0c8009238586cfa88a7d0d02f3f137f0c11512c70c50c37c77c144584125b0432c715b60422818c765ea84dfc10d76430430eb0474844ed0dd0c70cb799b4bc3fe0e03080a84800308658b2201cfee0010316340b689a0416e91634289c3c038512909fd090c016616013941b573f48502bc84e29d5a0645695aa05f1205bf18511284160501e5cbec4160f064422c1441442c1859b488286798070960603be03208df2cb0700d243c2f0e5040c1001681872) (p 1309 13 0x2180cbc0187d03093060363960a012b9261c22c184001907c018041425922c486a45850cc032)))))))
private def mkDB:DB:=b 189 (p77MapMask clauses) derDB
private def thDB:DB:=(b 541 (b 349 (b 253 (b 221 (p77Rp32 4 189 32 0x111171a11a911118b99c111111111111 0x84c1090a0418500a0502c04000) (p77Rp32 7 221 32 0x2040810228387020b4025c0d4a952b94a9120408102044810274081 0x1e14284ff83020c181060000100040003bf8000000002bfc00000002be000000015f00000000af8000000002be000000015f00000000ae102047f400f10)) (b 285 (p77Rp32 8 253 32 0xc0d01010101260707090e0e011c0707070c080909989ea4781d0909010a0109 0xf0498207f820800190a140a002c01180a20090a142802828140afc10010410410400c100008108b0c204200232fc10010410410010030c10430033c30800c304cbf0430010c10410070400020422c108104200004cfc10010400030410000c100100000c801880240a04e0902) (b 317 (p77Rp32 8 285 32 0x1160c080f0816281501010101100c0c1a0108010b08190d170c189d250f0f08 0xf00913c131206262661e0924bed9e10de70040cf04f04c04c05501388d85853dc3c4ee143df04f04f3e341822ce48608018419a19a20210208078218e0826541511741206240c4c4) (p77Rp32 9 317 32 0x174083e241207c12190582412090602c0201050642e0c070381e080b0381008008301e08 0xf8000000002bfe01178bc1e0301860182f0801c12040084052080800c14080402814030180d2f8000015f00000015f00000015f000002b053d0fc4d8582c160ae0ac11e24f43f139e862602600980240c4c4c03313004c4c460240c4c4)))) (b 445 (b 381 (p77Rp32 10 349 32 0x5b16103816081ec7e60b4dd7a0312c0400b541500042608c1405c08028070041d028090240a09024 0x7fdfe0397e0381e0785e0180e0f81e0381e0180e2f84a0e80c0e86e0300a0280a030182583a1384e0301e07830a477feff01cbf03c0f03c2f0040301c1f00c0f004070fc2308c4310c2f020080200811c1f01c0703c0f15c225327ffca57ef42fb4fe62ffb3f80ec00c59f00b807003812102b004c13209904f837c1be0ad02b015807607400484100ce1040ea816806e03701b80dc1f409f04f80fc07e0456a62ffb3f80ec00c59f00b807003812102b004c13209906f837c15a05602b090c0e8009082027c06e1040ea827c0b403701b80dc06e0fa04f827c07e03f022b5bff7fc09e0083bf806c05402a0c2822809e0c506284b825c0d903601b061608a0a5852c4ea07402b01580ac05600e80742960d600700741ac0d602b815c08a0566bfefe032f81c0e070b81c1e1a0d03c0e2f018180c3b0381c0e07048240c0c0203018070381c0e96ff7f8070de13c2783701e03c2e82d02e13c1582b03606c0d81b01a01c038440140280500a02e33c1b83701e03c07ad6dfbbfdfe0397e0d81e0789e0f852158560380e0b82e0f09e05014050140682e148520781e07a96c7f6beff49c070441b06c4905c0f03c1d0341b03c0715c1f10c431cc12048120941210c1705c3d0040107412533f99700e0443283301e03c1580d01e01c2b81f08610c1d8120240481281208605c0b83d0020040e8125bfe08e22e2444088ac882484a8818989824273400f1382c160b82f8000000af8000000a) (b 413 (p77Rp32 9 381 32 0xc0a8361b0d851ed6477048561309cbf81269343bcdd9ecc39dd06a15aa70fc7a020140b 0x2e8cebf9b2713259ff72c6afee58d5fdcb1abd8a59ffdf80978381818383068909098484838e8700878585ad86890589018181a1bf8062f8be0d80e0380a088100c8200f81e0d81a06806050141384e060180d8144980006018000340380e07a9ff3e020e0e4e0e0606060c1a0e1e0e0e3a1c422020023602420e06060e8660676ec9ff72cfeab1fd563fbfafc022f0580c0601050541a060308406120188c22110381c96010088c0e0100804060301a55fcdf80c93780a81981984d81883180f00f03381981989984c80c89b8350a285105101800f01b81817f80f05610d81802081400f019819b17f5f8045e0b0180c0208088340c060188420031184422070392c02011181c02010080c0695fd7e011782c060300820220d0301842100188c22110381c96010088c0e0100804060301a5ff7e025e0e06060c1a001a1a160a0a063a1c0606066e0a24040208180008060606857fd9fc07600b2cf815c0be05f01982742d602f01785b02d811b046823451605f0ba819c01002800415ec05002f0d9802008c12501402d80d606b035b55ff67f01d802cb3e05702f817c06606d08580bc05e0280b605b023608d0468a2c28a03b0040020af602f0d9802008c12501402d80d606b03580a1aaffb3f80ec01659f02b817c0be033036842c05e02f01405b02d811b046823451614501d80200500082bd80bc36600802304940500b603581ac0d6d7fdf809783818183068088080582828e87038181a1828902838080890080818181a1ff7e025e0e06060c1a1c1c160a0a3a1c0606760224060202021c06060687fdf8097838181830684040582828e8700828091828c89008082020102818181a1fdfe0397e00806018160585e06032038b2160022f8661e81e1981e378723381e0280a1c81e0789aa7f7f80e5f8020781e0b8180c82e058160f81e2c8580385e1987a018160193e05872338060285a0581e0789a19a9fc7e0291e0081605842048260080000086108861204e0601827854248180280a15016058661229fdf80978081818581838101018b85808b860983800013878c800781818f8621fdf809780818185818381018b85808b86098381818d878c818781818e062197a3f8f) (p77Rp32 10 413 32 0x48240cdda95a4f4e57a5b97a048cb0416656d1b519464d12f4291432cf73ad28479e56cd404996e 0xeca5ef95c953de8db3fd5892bfd0f80581103803802800b80b80200180180180000081180880880480200c00c02202200583803800000000000002286780100180380100100600631f5be0136024811cc11cc0fac026e026e0324013e013e013e0060009e002a00140286094809480598059803be11cc11cc006000600060006005fa271e004c0186030e004c004c0078007907a9f00a602f8212042407a8029c053810e0036006c00d802a001a02c402c007800f008f011e005308481090015002a005400a805080a104ce267c00a005000b402d400a001400480091e867fd1e078565180e0f83e2081a0a01602816058e43901e0a0280a0282190e0981e0788605816a5ffb2781b85d8c982f8378378488008200258128258258cd0cd01b8200200200200438438ed81181b83d843825825b17fec9e06e1763260be0de0de12200208009604a09609633433406e08008008008010e3b604606e0f610e096096c5ffb2781b85d8c982f83783784980080182581281b80c00c0ed8ed81b8190190190190438ed89382184382582581931cb2fc0fe8c0c28a0041c1c3010244c240c080884840c40846408090d237bfec9c0d85d1920bc1b8370920cc338241161144384308606c128251082108781b04221c548210420941281e5affb270361746482f06e0dc2088304829c2989310e10c2188410843c5783d10e2a40d83d00a0941282503ab7fa381c2a510183c1e190484c0a27098cc86211081c4221298ec8621080404205028852bfd930342e1901706c1b09020104530a44910c210841204854084540f457078431500d078020481252ff64c0d0b86405c1b06c240804114c2910c210841204854150870341e10c541240d07802048120854eff2fc010bc1700c030381d0140b02c0b02c2d0580a0400a0040308010004070901c00c0300d49fe25c0583104a09c0b81704a12c050470460ac2d05a06e0b43280b0160b4108190320640cadff3b078f09c070f87c441b1b8407a1e0582d0e87198c50e450803c1e31080703894fe2580a0c02409816058140904a1182206018190640282c1902a0280a0b02006018a40fe8c0c28a0041c1c301024084c24640c84847464408408090ff4703854a2030783c3209098144e131981c86431d8cc422121840200502a503fa3030a280107070c060d170b19020221211d19100321030303020242ff64c0d0b86405c1b06c240804114c2912412048761d857124210841e1d80d0781e0481252ff64c0d0b86405c1b06c240804114c2912412048761d85712440084760341e078120494d7f67e03a59e06a0760760be08e11e07a07a07a07a03c2261121120ee0760762fe17e03a27610809a11209a79611220e21209a0880fa1120760760cac43f8fe02c8f82102e05c0c82208a0780f01e03c1841803005e05c0b8a50a402c3882e0300c00c16b0601d42e81804e1101801702e03d6ffbf80cbe070381c1609098683423088441e071986406170501014830208c14080881018070381d2ffafc022f0780c060a0a814160b0582c0a25090040e00000bc02200200438120180c160c4afe3f80b23e0140b8170280a41183706e0dc1b81b1121100f83c064080191d309a2003c80e01602c4001702e05d6))) (b 477 (p77Rp32 10 445 32 0xd8040115a04c149da6bb3ea4088325c55b020c300c134f13c4f02c4cd345e9625e97a475688a012 0x397e332d156b3fffbfc0700cbf05c0900c1705c0701c0f03c0f01c2701c1300c0902c0f02c23000230dc03010040100405c2353df1cd9599df717f7d7819600782be0af8ba62e997d60e2818e063884e42785ea17a85ea17a82f42af82fa08387c20be855e0418c8a1c405d8176019e0888222088822205f0e221760e6605f01ee08b822e07db90f70048b1fe6cf8183002e917c0b18007000e082c2c38b1f080e101c01205ff0bfe17fc2ff82ff05fe105c105820b030618dc2db05b6017e05fc0bf817f02fe16440498024092805bc0b7847f7a6efffa7e054d00299fd3c09ba001b000d81ca426b626ef070d8386c056c08d5046a8235411aa0e53039481ca4145e07be0ae186a80354029b7014f814fc0a7e053f029f83df42fd20adb023500ad8056c050702838141c0cad158ff22fe0306002e48be02c6000e000e04160b0e163e080e080e004805e205e205e205e202f0082e04160416092e061a0c6e0b6c0b6c002821ee017e02fe02fe02fe02fe0c360b2201260048004802de02de02df07b3565667acf289f5d6dffbf012004778ef07a03c0780300e01c2083000426c298531de14c1180f042084778070423bc20841022044088415b3f80105e0bc1980300601409021022084038110000040480902216c1782f00203c0001202400c01803026b63ef020cd83062418302101190a2cc85063458b0a2c089122cefe50cfbf024013bc0f03c0701c0710430018b1094532c41508c550842101c3d01c2110441044110444153bf024013bc0f03c0701c0710430018b1054532c41508c5508441084070f40708441104110441153bf024013bc0f03c0701c0710430018112c41514cb10542315421084070f4070844110411044415341ec8dcf9eecff7f0197c06070385c1a1b0781c0603178643605068381a3705028140a088cc0e110381c5e96447fe2b80ac51100f8fe3f83a2d0e2388e211822119c15ad6a0b0ae01d6a3c8060180682208a5ffb2781b85d8c982f83783784982284586983481b81d01d0ed8ed81b8080080080080438438ed893821825825808313fe19e02e0c602e02e06609e05e05e02e01a03a19654e08606603202e02e0200200200201960660660661dcc5ffab781b85d81b81b8ad82f83783781b8268228edaeb86983481b81b8080080080080438438ed82182582582590b317feade06e17606e06e2b60be0de0de06e1220023b6bae09604a06e06e06406406406410e3b608610e0960960963e8c7fc022f1783c06030c8345e0a0d82c0a2b008a4000000008041019818140a0500c061a4bffe01c5f8bf07e03c0786d07a2fc0403b03a0e81d02b05629c02008010020219bb00e01c0d8370560ac0780f5b83f017c14d09e427907040bf02fc0c1007c01f007c0bb003c01b00340a102840fd03f4203080c05f09e4279006401900640190afc367005c05000580cf005c017027409d73305f) (b 509 (p77Rp32 10 477 32 0x6e80b0300c03c13060220882f03da80481b08017048128243200d1e059d86d20da56857ce3469df1 0x1d527f61f029801c00204507c83e4b0e04908a809c27e09f04f811432600b12e89740ee012009004804e01403a8a1450a01403a8050052d507a9f987ac67cf27efad8cf51431367dcc34597ebfc1fef71cddb67cfeffc07c004bfc0641cc0a80740dc0dc1540040a80ac39c2140743cc3cc2bc03c0940940941740dc3cc10408c10427c0740740dd8cc1ef91aa4fdc92f38fd5e357d8e5f6397aff2bf80c600592be0158056015812e013820e083807c0b0809e097812e04b81f606982e802b82e808380ae04d80be02f80be05f80be0d980ae08b80ce03380bee6abce26db5bbfebf2fc010bc1500c030000301c0c0100301c03004010080300c0102008020030180300d4e0d9cebf9bf01900b26f01500300305302100304704709009009004302102107906f0bc0270170271e301700b0170170170170270170600030030a809062bf9bf01900b26f01500300305302100304704706006006004302102101906f05c05705712300b01701701701705700000300304804862cff1fe07700bacfc18e08f047893c17223f2b1823c11e3a31d18e8c49e02f1df84ac11e0dd03b85dc1760bb1af82ac15601707403a01d00e80bb82ac11e08f15d35ba7fc9fc126c013c002dba7c1e4c1a1c1a1c14645e7cccec18dc18dc67b467b467b407dc545442ec1a1c2e84126c5fdc2fec2fec395406bc06bc002c1fe81fe81fe81fe85fdc06bc17f42fec1b5c1b5c17da0dd3fe4fe0936009e0016dd3e0f260d0e0d0e10ba2f3e73860c6e0c6e33da33da33da03ee2a2a217610ba09362fee17f617f61caa035e035e00160ff40ff40ff40ff42fee035e0bfa17f60dae0dae0bed053fdbfc0de00753f82dc13e09f123845447e61304b825c73639b1cd891c05e3b708182040de11f047823c61e0bb05d83981cc0e6073047c1760a70538ad1afbf8bfc0a7005cfbf045c11f047c31f06143a7272c08f023c58b162c29b0bbc2ef05dc31f068c0d1029c1b7036c0db046c03e046c0170588162058816206dc11b04dc137047dc8fe7f81747e09c1782f06223cc189b1361ac1782f02e16c168170ee0ec1f803016080058340680d01a07701605c1b83f05e0bc17adaffbfc11c015afc1dc20c20c22468d10c05c05c07471c71c4cc24c24c12444c22411c59c2cc2cc05c24824824824859c0741dc0a420c2cc2242242241e98) (p77Rp32 9 509 32 0x1465a6038a0282c331984d88201804398030180f500f0dcde9349cc85af4ee0803831d8 0x738fcbf0042f0440300c040040800c0b02c0f02c0b014070041f01c07014070240300d49dfdf80978281818200840185878283848f8383858283848181a1e7ebf008bc12030181806080182c0603028342e07038140e030381c06030380c06034b43de196f1fcd2eba1acbe3f9a5d743597b21affdf80801780828003828285828285810a86868682800681a166ce8eef66c7234e8eef234f9fd8f80f80081b81b96380c83981502a8798418418418e189f84f9cb82a80081501580f84280e82a87380781281281281287987082480e80eb1ff8fe02c0011f0140281e81e04e0540a8590b2164968d30d20440400806e008300d60c00ac3280c024048090120c02582500f01e0356acd74cf8c5ffefe032f81c0e070383c16090781c082f0985418110a830100804020420804030181a0381c0e97fdfc065f0381c0e070782c341a0483c0e041784c080c021ac180804020100604020180c0381c0e084bfefe032f81c0e070383c161a0d0241e07020bc260406020086b060201008040181008060300e0703a5fe3f80b00647c0180700e06c0f81702e05c0780700e17c0b8410481040b82404e00c088110580680d0590d60901200700e0696d4fa5e9fe9fc06c014004a7c14c0f80c41f41f40402801f40140f810410c37ca740042c405c05405c05c0040540140140558bfbf01002f05020505020a0003030103090000000d3100000d0200020242669fde7dfa513cfec7c07c0040dc0dcb1c0641cc0a81541745440dc0dc0dc0dc06ce5c1540040a80ac07c21407439c03c09409417420c1743cc2ec1740740745b58))))) (b 733 (b 637 (b 573 (p77Rp32 9 541 32 0x9c49a3b1d813e424070180c07410961ef81f7305a4cfa8c01c06030180c0603010681c02 0x7f3f8264f84e1388e078502782e13826099525482a198761d82409096259521d84a1402a0b82ea5fc065f0381c4e0f0a03c1a070301c06030b08442061182c160d0686c362105834280703a57f0197c0e071383c28060781c0e030185842210308c160b06834361b1082c1a140381d2bf80cbe070389c1e140d86c1e070180c02050292c160b0a050361b0282c1a140381c0a95fc065f0381c4e0f0a03c52070180c6e3910884460b058502821058500e0702a57fbf80cbe0b0381c4e0f0a03c0e03018dc7221108bc2814108505207038152f9cdebffffebf008bc1e03018282a050582c16411a8684a120081c140113028020510040402000804060305a5ee1ffff47e0144783f01602c118280a2098130261a42ac2a8170162042000500a0c819047000000350320d21a40580b0161f16ffe8fc0288f07e02c058230501441382704e3545685602e02c4084000a01c1907e0640042386a0641a83500b01602d6a307e4677e025e0606626230160a325e320a0e321a203020342002343406062286a4ed7bf5f8045e0d0180c1a150a8281609098143a1303864201006040020c060341a030180c0496dfdf8097828181868a8a850584828483968808098608008606068181888121f7fbf80cbe0b0380c5e21180bc5e3f0387c0633078204e30180c042611801c0e0e18255ffffff785f2fe1cf) (b 605 (p77Rp32 9 573 32 0xb08483d80d289c141a090c28341083facc0c0380c061201021dcce06319ed14064ac0603 0x51dfc098033be07c0f903126294478b703e12c078bc8362f16f80f0b616c140e51782f052a632f22f0118235b529ffd148e7f823f8cf01900303b03b23301103b11d03b03b0c808f0a30470511230170c301b1ff13d0330380c803803801301301f63da1ff1f81280180281e9c781080f01e83d83d83c01984b81983282584f85185181e81281c80900900000980005180180980980031f72f6995cf9ff0c79cfa3e7f3c319e7e5d3bf80cbe07038dc1e2f0b85c2e0b0781c064f03850c61406834562b0683428141082c28290381c1c95fc065f0381c6e0f1785c2e170583c0e032781c28630a0341a2b158341a140a08416141481c0e0e4b50defc04bc0c0c341c4038383844241024184c08c40814140808401408140c0c2d0a9603c000082a42781082a0540a83c02b02a2940004200a0b0da82c00e0bc178010f00100002c058014028005ab4ebffff39f877e025e06061028060e320602023a2020220a0a0606200a3838060e060685f8097818180060e81808090818388080a808088008a0a0181a1a837f7e025e0a060600180602023a06223220202e202828060685fdf809782818193080803818e8187008489091583890908048489018189217fbf80cbe0b0381c0613108090e1f0781c0603178743a1a010844623388080e071fa524fffbf8133be00c1382718e13c3408908e08c098b106e23c548a91de1a0340a90d0344138275bf) (p77Rp32 8 605 32 0xcdd1d1cacac7c7e6dddd0403030701080e0c0c03030208030303140810dad0be 0x35f005c0810a0cc191e2000806181820638103000c000000409d7c0170204283304878800201860c0c1031c0810006000000204ebe00b81021452624747871e0cd861408515040800a00000010275f005c0811c203880c2421f162ca2728501ae0000387000409d7c017020480a100c30d02180030624c095e0810324244810274df005c08120284031a04300060c49812bc10206484810208e9be00b8102405080634086000c1893025782040c909020411d7f7e025e0a0606302a100e2e361a020e0e2656269a0e62262606060687fbf012f0303031110100a1108210105050d0d1305010d0d03030343fdf80978181818005108890839080828286868982808686818181a1ffd7ebef473cf3cfffcfff9b6d7d7f63bf970101012503010e1f07070307073d01070505070e0d0606000543bf6f01031b0503030501100b0501073f010f100b101011000743de0419b060c183202c187021e28112247902240811001ce))) (b 669 (p77Rp32 9 637 32 0x61b383e180a58824120902d7b32098100603038201cf66e85250e67339818fa70b15a2d1 0x7f2e0c885061c38306040a1160c1020c0bd8206841021224eff53030e14070707082111010007030487040f21040406060043ba1bb2cf8e1abd8f2bf7f91f80284783b83502f02f03502081901d00083500b80002380200181e04181e05281901e01e007805805b17a1bde86fa91fd67ef020cd83065c78f0e04a831404011ca462850a41a9122777fdf812009de0e81e078b6448a2258b4c58b6168060300e5780e06896030b42d0120882256a95635fffc30be31df8097818186028087038181808881898182828181808286868381818181a1241efc04bc0c0df070d41c0c0404b41c901f14141440141c0c0c7d0d9e57efc09004ef03c0f010490a4490a05b03c251d4072dc6b01c2d0b4290b44912411044091254bf012f03030411070f081309151f130505070501010f0f010303030f42fc04bc0c0c10441c3c20044c24547c4c14141c1404043c3c0c0c0c3d0bf012f030308150713080b1b030d011d071f1b0505070513130303134258e2fc04bc0c0c7c4c401c0c6c0c0c2c044dd44d34242420412420204c4c0c0d0f7e025e06342e0e100e063e061e022662269a02020e2e262606060e8626f802e0488b100c7810e0018312604af000019212040823af802e0409014207030c34086008418312246880408189120409d7c01702042833048b010a0418d0608195040838300003860204e) (b 701 (p77Rp32 9 669 32 0x203c16087808c1f1278851ddb6673adf6170a0522102713ea22a45f24d44060780814e6 0x5d52ba87d73f5f8045e090180c1a01080ac0601008400e100c00402101180c060308255f42ecaceb39c5f8097818184010283958d8195838098880809898d89898984080b980409818181a1efefc04bc140c0c0c40441c304c4c4c24941c1c04041c1c1c1c1c0c0c1d09963fbfbf012f0503031b02081b2b171b2b07014d070707210713131303030b42ffeffc07c004bfc17c1cc06c0dc0dc2d42641042d40e40ac3b40440442140743cc3cc53403c3cc2bc25802004425825802007407406989bf7c017040408510140850204183023c1830c1448308040863ad7f7e025e0a060626164e462626460e461e0808222406080224240606856fefc04bc140c0c2c488c4c4c8c1c043c3c044040143c405c14540c0c1c090b63cef86ed786ed7df809781818387070582828380868083808e8181a08d8282870192870383818181a16077e025e06062610100e62126226023a363622362222100eaa10262606060685071c091060c385040838112244830204a952a2498912354870e0409d63a077e025e06064a160e32ae5aae062c027e6042127a121215424a4a060687bf012f03060b051d171907050905030701210303012301010e0a0e0e061603030343dc004d05b3c70180c03cb3c1040bc0bc00071c7336e0008d020c38f000c00f163c081003e00f00003a60e1cefb8009a08210039040600208000700e104199b8009a08250c8108120880061a01be10418618e65779dfd9efebc144cac142c2c30140808c87c141c1c1eac1c14c818181c1c1c1d0) (p77Rp32 9 701 32 0xc0e764d260a01c0e100780dc40b8cd2de6e10600804030602c14137e81a54d48cc417010 0xbfebe0588e239ae0582e0b88e088461786a118b222826098123b88e1182e0e822058280a0280a05e0e83a0b82e0b8aca6bf95e074d19a32560d41d83b1660ec3b83b1843084203d07a0784d8770220ec1301d082104208410762cc220440760ec1d85f5bfe3c0cecec8c1c1c1c5c1c3c304c68684c3c041c100c20202020187c202030301c1c1c290ff8f033b3b2307070717070f0c131a1a0f050704031308080808061f08080c0c0707070a435d94ecc3de37ac6ffefefc04bc140c0c5440ac1c140c08050d143c4028283c3c040c0c050a87cfefc04bc040cb42ce4712cb8ac1c0d54fd540c2805552c2d2f6c2c484894e12c0c0d0bf7f1f80a4783a0589c058462784e1385c1282e05806058020284e1184e52846048120983a1381605a9e7ebf008bc12030600c161c0380c16030280416010583412090484c06034b9fdf809780818d05898484890283818d858d8183808d858e858181a1f47ff70eb1fc750c8fe7ebf008bc12030183402182580c02070091c8e101b0d802250800c06130c259f8e6fe032f81c2a01008701e093a944ea070880c02111f0f80a1c0e0e442a31c8700e070e25c73fde0419b020c390661cf973e0c1813e200870e38807004039df7fefc0e0f3781c1e1f21b3c3e7f2f9fc1e0f039fc46070f87c3a1d2187c1c122187d2fbff7e07079bc0e0f0f90d9e1f3f97cfe0f0781cfe230387c3e1d2187c1c122187d2e3dfef020cd81061cc530e1c183021cc012020411103cebe57)))) (b 829 (b 765 (p77Rp32 10 733 32 0x4c4177641e4b90e4394a57026831ff0790508d2e3959d735c179540525da546344b15c769f25b564 0x23f3f8168f8260b82e058560d8401c12e258164488836850211121002e05884150a00b82e2629f70feecff1fe07700bacfc18e08f04781dc2de0cf047823c11e125267899c0ee51b1468a3413e06f0b3805c3a21d128d84940be14604507441fe08f047b5be5ad19f7b8c171f0b85c16430d80c060308804d2341a044de172182cd2341a06c220b3484406150aa58f7a1203de1616125c101616160aaa545452aa5412a652520a021a0a02a60a1616863de8480f7858584970405858582aa95151480aa9504a99494818280a982868585a18fbd84c07df0f87ca6150783c1e0b0482412ad2b15896055d97426a128140520f04a8416091188c02963ef61301f7c3e1f298541e0f0782c12090482408ad2b15896145d97426a128140701007825420b0488c4696e246acb3fe3cb47c7f013801c77e0e301f80fc18e0bd00f807c03e089009804c02601300483a40e807412d80fc29a02714c853029809300f804c532089109804c08e047023b5e3cb47c7f013801c77e0e301f80fc14e09d00f807c03e089009804c02601300483a40e807412d84b404e2990a6053012601f0098a64112213009811c08e0476bd6b38f7a77e0a16a60a161646162e2e105858183e3e1e8e5e2e0aa652166a22a6100a1685b3e3abbf839f84476830488c4604179a4bf7f06818be38008042244460341a0d069c4be000085c2e2c4b7fe0c3b7061c3831e9c5af0e0cf910e0c1831a50204081158b020c69dc1fffc1dc35c05dc1c1fc2fc2fc2dc71c26434c17c17c4bc95caecaed55c1ec0f41dc43c6a017c2b82b82b82b849c4bc4bc43d8ade0a58fe07601605e05eade0c60be0be21e0b616e0a40c833e33e29e14e14e1ee0f607602c05e0ce0ce0ce0ce0ce0aa0ee0a40d60d614e004c59fc7f03b00b59f06305f05f10f05b08702f02f05200219f19f14f0a70a70f707b03b06a02f06706706706705504705205201606b06b054623fcff817802a3f82782982981582c84d80b80b81083709789787383983985982c81780780b82f02f02f02f02f00882380882583981084a82c82c82cb11f3f02a3c120b0580c16170080c4a250287c1e0f0b82c200c060301805058141a0f00844160b02a5ff7f0197c0e070380c0e0f0d06826090483c0e070180804630381c0e07010080809010300e070381d287f88fc03e26f137823c10e03f01f82fc01201303381ec1f60fb03f80fc02600900f807c07803e01f00f807c01310f81ac0d606703380fc07e03f6bfc7c06170b91c06070385c0a0b0707822111385c1607048140604030180c0607824120e0701c0e020ba577f8cf032801c6b635b31981740c6063109838c22e0af05780b03680ee062831418a0621b28aec5d208303181cc0822ff09c819c1520a905482a41420a1016014014208b045b5fc78085859180818185838783068404008983818180828282828484830204830300818183a1ff8f81cee772383c1e0f178848619138d46a1f0180c020703868341a0d08c460d1f84446190c83c1e0f0625aff2be07668e68e4ae0d60ee0ee2ce2024060ee30a30a2120f60f607a1de0460460220760761901901901902262260ee2ce1122260ee0ee0ee0f4c6bfcaf81d9a39a392b8358298298118118b388090183b83d83d83d83d81e87783b83b80881d8eb88486406406406408988990983b8b384488983b83b83d317faf0288c466b0282c16230b8bc2e11088240e09020ec2e0b0582c0a2f0d0442211088743a350b8383a0b0588d2bfd7814462335814160b1185c5e170d044582204824083b0b82c1605028442211088743a1707074160b0588d2) (b 797 (p77Rp32 10 765 32 0x743d0e0190380e044090241404c010043f769875e40c5b9520502209e6675170531a4564d74851a 0x2a8218092496db0282180468b089340a812068e080260098026800b0582f2fc29998876d97cb6012496468bf802c23e11f045805c02e077017847c19603e024012001601b006803401604d026804c026013009806c01c26f003003407c03e00b805c02e0216a9f80105e0bc148030060340980705e014068030060040680600c004098130000000000001a0144180d01a00c01803000b5feff00e2fc1b80f01e174168170560ac2f81b03606c0d80d26e01c2780a0de13c0500a0140280b83706e03c0780f5adbfffbfc072fc1f03c0f0241303c3b25c9712c2f05c0f09caf0ac150fc070dc10040100402b10c0f03c0f03c0f0814ffbf80cbe070381c06070780834351a86826090497c1e070180c0e070381c0e170f824040c0381c0e074a6695ff70395a7eee1e2cfef18fe016a01ee0032186e186e08c6026e026e09cc05e8013601360136012209de04ee04ee0066121a090c0b9a05cc05cc04ee012204ee152a02760b9a01220c160276027604ee00e600e600e706cfe0fb8d660149b766dd83661cd87360c605cc0d183460d19a1aec9887a36a86d4305860a22382820fb829e1118c16686844611185da176918ae6f3ffc2289d012de41f8770ee1145806a0760ec1d8f317a2f49689612d0540981131a318228f317a3cc5e811022b4d1fe0a45c80509a01c238470520381802304608cab80d00c01a7880b0320640602909655cab8650cab6539bf81dc1f6009329826c1b60db0a103280c60630318514446111088981c0ca30d0c30bdc2f617b03b813c5ee14500a805428ad53f7f0340153c1b05c170481c02c0b02c0110c210840306c9d138a114050034172840102c1705c1b06c0152ffe05783060c50406444083230b8b1604097060c081020c183067699c937f008bc160301804180a0383442030900446110880446070e80402010180c06074a333926fe011782c0603008281007068180c210800446011181c3a010080406030181d2) (p77Rp32 9 797 32 0x403802100402c160b080381c0e05824120a050241c180682c2608050303e22aab449351 0x84c01180098900a01402f004c013004c013c160b05c1705c2c013b5541300580a61e2626099895700021373000004b804421071f80a478160502a0a8320504a2000e1f80e058361d892778320c84620908550322b84a00000a5c22bb38b0010401831c31cb0451571862c514b2ca446246041320100124d0c16c10c0d7df6950989c4e070783cba072e974de134184c6e4aa9cad9ecf1dcfc5e3b1dbedf671d18b8ba5d1f8fd2))) (b 861 (p77Rp32 9 829 32 0x4825048310844226d232c5448a3f06c180f060441601150903e0b3f47814602a0f41c01 0x142a17baaaa9885daa8091108bb88915aa9291759c6958003094ab28c7bd8c652acab2a4818780931c499a271333311171003377f322010132209240058402e08006ff8200238e38e1861924887821961865be19238228667e08008618638e38618648201218678a182086399f8200238e38e18648201e48638628a08667e08008638e38e18648201228a0865995d0131310afe15014d412017f04000104cf8000000af800001510bf04104104104000304100004000000c87c3700001034100340b02c0d00c0306019048090040d0040000c050040107c030040153a1fc10410410410000c000000cfc104104104000104004cf800000000000055804) (b 893 (p77Rp32 9 861 32 0xd8746826088101e0c078c438460b058061d0b056542e0603444230a84c260d090300211 0x15d05413a20030924874804a4a8d8049149a360c0af42160179c2c910488048237e2a0024364935d041218410df82827e0a09e9fae909f8282400f1277fdf001dc1a07038041a0d068041e030180408020880002000480c0201008000203000212f8000000002b013c85a2a882224ad2c8486a954254a84a9509802d0313c093f04) (p77Rp32 8 893 17 0x67f2184b532523682835341f29111c121d 0xce48200a18610408200608209997e025e0606161a7aba0e8c061e0e02141818620e0a0a14141a1806061484cc1e1c80444024c404564448a88988d89899fd88098114300c00048806000097e080000080002000102000019220aac8009b2c9ec9201246b2c91c9241246a6aba2895b6affb006fe61602808260c853401044))))))
private def hot:DB:=p77PickHot 11 7 0 128 0x826fbda533829e3d0750ad11930e023d776eed59e13917e25e2f21640854c768ab9cd17c7e0e31502983fc1f814f305791c1ba2d6338e91c42a84b4166984c48e8d61153e8700da17c2644c0952b45449b92e1fa2a46a8cc103180918b2120c5047c1d108fb5c9159202284458a09fc5189d0de1b62b04e89111cfa44db8e1442204e09386033c468829f84a44d09e71e201d70d911323852ca024e2904a08312432c6e09f93923660887146214430c9
private def rpDB:DB:=(b 1102 (b 1006 (b 942 (p77Rp32 8 910 32 0xc699c84f3b5d8d698d3e2c635f4c4b908477633e4f4b3b5e1861161717171719 0x6082da6a2171334b1c980664e0868a4d6c0bac8f0d4104002ded810d4104217eafb86bea9ca4281d9e878011c9b0d80b37043410607d54a3a8f2d94362350411cac0878015e7ec4c1108c07803a9914991b190442001b25ea3504bdfa781040f0015d35848d410f2c900a64aca208680411cf4fcb410d00ba5f411a8208592005f4964bd1d9a821a010d410408000f237453f518498c00208207dd7a7590404ccc10d06a0823a181080f001717c9b75e9d1a82086410002b9fb11043402301e002326a1d4a0868046020460c1d81828153256510442e763504103c00865fce79ba3733a64aca2088435041000773167ec060014c9594411086a0820dcc411086a08239a81080f0017a8bac8200104103f3162a0884603c01cbc8c9a8f538230211808114990b1f0442001af3ca2954c08680465bc400aa3e482ecf470e3dc8ee9a957fa8005510205a53a0b47dc1685882ce9305a5d102) (b 974 (p77Rp32 9 942 32 0x1d85e44636f938503c1d31833152617d20406c12853176c08856340ca60f6734f2b99c2a 0x4b6f46505800486e1e20593d75dbdecab5970a3caf36e1afaa72f27985d3b6f75c490a0e480e5680d0a1b02d2c01064edd2dbb32816f1a21cac00ac978afb5dfe47c4e2fe6dc35f55e15ca428395bb3d724020340b0031f19978ff1a80d02c0047622c2000278b2a836c820003650660bb208000daafbbb9787846210852b28821a6e0b1af9800e572141c900ae9d640b279755c900f2762f83ef7ab7d8525b9a69808901a04111953cdf03db410590b95803d044ca09b220340b001156b4d30112e20340b0077f2f27aebb7bef7be480e69a60229240681600429f19633f7910001bbcea985755dddc84210a56510442009214e480e69a6022406816632c8b54c105590400088522c6000251dc79b70d7d548502a5e42affb9e514aa60434c4767ae48036280d1db543605a5801fe34cb78f71e61a5890a054bc855fafbdc35f54e4bf60101a058017cb789bf0fd900437282427c422cfc002c25000bb3d539763ec3d7e48a9e7ab75b021a82080043130434021a820810ecaecf40c3c00764682d0d58118048d0086a082000da4c75584b70d7d5390f31b0434021a820830004b0416d2511a2933471c98066360868a4d64480878013c97cef190a036328f3d5b708849c97f8125530d410475b1e005f2596b36504) (p77Rp32 9 974 32 0x8408c60a15331662331f930525ab1341d0aa230ba1f47538937621118a9944b701acc048 0x64f7dbafd9723b374aa421bb95d39699e1e8c4735ab18f3aa2d0c34181d039280e7c3285743f9ed8694000596699ecb8054408dd70314870fc00785c9010289fd102e4edc97d395797b184c2d5c8e3390cf691c2315ac5466e12cd4c037cf5c40681650d43c60039091071f0d6ced04821a7cd6924cd1fe5a23458a1c8488526ba2cb2443e2c9353a64a5fe1071d19034b8010eaba759040005f8bf2503820b210df1d9e820b210800031118d9040004c1858e4c0330d041634002ba372f0f03c4206e2f767af6321406c7b6aa5e42aff98d7d56e724064021a7a7e5625f057101a143605ba0026f3b02c110bdfc9156b7b99a6022c8f4fedd7101a143605ba0017bcfd0fbdf3bed7dceb710922ad69a6022c85cf4e96d01a143605ba0019ef3c866cab5a69808973dde47a7406850d816e8004f5a526980588970008d694165c0017d8c0b0442f6bcad739a69808a428212c01b14068edb91e9d52f2157ea1b02dd000ef4a55ac0885ecd7179fb190a084b006c7b6aa5e42aff9a69808b235b8872bf4e96d01a143605ba0023e6ef309600ab597269808b23d3a034286c0b740027b67789907eb59cb5112c8feada4a23452668ea4d5c43d4821a623c246f8d93649a7d753252fff4e0095472601b10bf76940681654bc855fa872908bb4fb208079107a0d0f062ec3c00492f4be6fd1de156b4d301109797de5c406850d81696b61a005fd3f3b34c02c442400476bdf7d0f9f56e43366ffcef9bd6e212455ad34c0442480d02cb800c74a0884e5c866e497101a05800ccdc25a090f165506d904000af54ca6980588848008))) (b 1038 (p77Rp32 9 1006 32 0x5d0a99b3110b9832290c894524f5608245581b8443830108844045120b042501f0602ea0 0x8190444342f491c41f7767a8c62b04334643102081e004fa8d12040049b29aa9c9aeac549920d00298e0444254408dd71797c3c3000b46d4681365521b81125b4d12280b493ea341858072a805068017e6234c702a2046eb81e18007a27ca000701e9325ae92e9a292a6459e3eac101a9c55e9be00040cffe44f03c30b4d3000a6ddb0d000933c00294ca6ca21cc5b61a001244500699298e043c00448a504494c9e383499660482086899a055435e3c009767affe1cddb61affa5755dc850202b1fcbf8fd2c3f08139251fc74a2046eb83dbf75fb118f0c003f12ffd826d3fea86622c6b32dbffcd62f234fe1724a3f8e8e47f89f314fdfb97f6b93fc68ce5408f68f0045fe624ed3420017fb831376a85633dfb74f68911e500038b6a4001f36c8001feb8aa7cdcdfe7001bf4c57000f6dc530052122cb20007ceae015102375c0f0c1319cab977220400371e0017c7b82f073ab8054408dd70abd38f58f24b2c2fd88c611) (b 1070 (p77Rp32 9 1038 32 0x22948ea211b880d2202b848241d112f0f67d0db2880462f1647a387b12288190c8f18221 0xa07c67cb6c3464003c2bb62c1993fb6365880f70453e15614cb9225a145adc4000bb7620001d3d6dd6e440005f74c800383a5a22909a9830c821f0d8005fc664001e96310f8e0d4c9420dc009847061141cdecd61414e94f07d0928f704418d44f32cc19b612d89148c9384341ce03527a3ed3e99483d4c6c70866a5082f0037e1815102375c27470c3918c3ea4159bfd1610a786a749e9d9b84b7d102120b8f0b860dc420cc60c005351415f960d5b0ca0bc006862dd502db32006a1fa20c409e048a46493a3aa0af82e4630fb004f09d1c004cc82b3eb9400d41a772a92545a181a0a5967a100ac45ec77595ff023600a8811bae1d1f988c007ad3a3bf87861ae85d9eac0e18b2a788ae522609538abe08d590ee0850e4d1c90d7107de31890dc082207e05e8811bae1d1f988c00507862190e00148f000a5b4c14a0800121a20a1fa1ef5021a0c2e20fb8446315840e811540df90f002930c20003) (p77Rp32 9 1070 32 0xc8dd27c540861f87d0cb413af56c086542112918d0299cc82623c148f4dabc2605664eb 0xb6a00153d70d71710005b693593489433a747543843354941ea644a9fd04cb4a010d00a0e4ab588b2401b9d10212352d0b8f224c522444a2060de0be19dc8f9f5db1d9e8775324077d95ff13a3a23c7462154060eef43bacaf10bf8ec5c706f10705e980065272415c785cb06f0ff05e2cecf43c22f7e8c5a89828901111b116d91135184d7630d7a1e117bf462d4762e783788382f4c33398c0571e30bc238f6c42956b13641bcd30110c437c17a60a2404443ab86611c7b6214ab589b20de698088621be0bd30fa4c3ac3706f10705f518c4fa2cecc62ca8b51c9c3d705699a03ffa82c2d4c772d8e25102d6e7c2d0ff0ea510df0970e621082d8e10cd507200addd28000e1f4eedb1c4a1ee11e19459d98eb3815168621e5adc42a00a1d4a21be12e1cdb1c21a0e5a9dbbea4201d25db5d90e3068e1dc77595fb86b8f0eb440005120220a468588b83ec820002643a93a784b6b7108416697971285f659041687184965b843de2e4896b61a83d6c70866a839007fab665a870866a6cb1286f7875b184bc627d167663545a6c8390010201ace0c26bb18027691e29e3ab23436b64b62c34c238b431c25e313ec33c32c2fb84313ca13c41e88420b641cb53be1ab29435b8430dc0f055a184a477a77e84e10c36573a12510883125bee7c102782baf08829d29e65b8638353ec627d8e181104e70868396a4f061561364545a180022c62050bb79584f78c4fb0624f284f03dafc32a7f309b81f000785c912d6c3428cb3087bce10cd4d905a56f56fd58b9225a16d61ade16480709aec6213c42a3e1b20e70130018)))) (b 1198 (b 1134 (p77Rp32 9 1102 32 0x31169f4aa4e97a6a9c55b219291489e1ca9a4426528ad4ea52249d0e090be8a7a8c5c250 0x5a2fba91b4e66d3e1646c80150ce989d1d1aee10d12ad44c421b2dc248c454c53d438433564452c37e0265613de313e8b3bc3644ac6ab31470df81584f78c4fb062992d6c344f284f0d8fae8e038d17c30709442e263c14237c2201655062242d182548da73369f0b2c800acd261f686860b9bd0905c5d314f1631078112e00049d1ccb308719ae10cd4d80915f07a9912afdc5d706a7d15f91bd107809912ed912a009010869e3247f6e8dfe2ee2df899767b4aa8e998b22be391c0cac98dbcdc548df4dcf322cc57472df34072500e998b1b14a080aceb18a7fef8b031ab80544083d186dc50bc158007828ad04032a14017c58649525c02a2041e8c3003e03be2c6232481510215083450e42441c0021e1fce645c964588017244b5b0d0a1b2bed86879462c95f68726018c8e07bb943f08b59b53a3a2ecb229c0189e3ef941a8b98b32c0066d4e8ed2381ec08b743f32d996c81a3f5328b7545a182c8a7003ba7e116f8258ca1c0f1600336a74745b8c4e021609f8ca45aaa2d0c000b08d3c599d3316601f97cfde5000f0b9225ad86852e9c069e2cce998b3013946f66f3282ba396a8b430d0303a03928058d885c5d714f15f0e7809912ed8fae00912d6c347c56c53d432db2cc2184640d452c3fe02656706313e8b3b318b2a2d0c384344ab6353975575dbfc48c17462ae992972ca000222a611cfb1c5bc2c173d74c3d2c621f1c1a99603644a80150a2b6714600d724fe40384d7750a8b4306dc7567878a189f28c414f89b8992e48968516b927f201c26bba8545a180062a2d2d88c000b725c0c5b4a0453e26e264b9225a145ae62749fc80709aec62a3e0015fee505b4a05516860008) (b 1166 (p77Rp32 9 1134 32 0xb6b221a855923922b0ba1a599916904838b61c848383875094724d1a1d4aa391a0f2fcb9 0x2ffc23b3ba0345a29382941983839b19b2a21b3931c4e66d487f7116b36a7470048cb2ecf691c0f4869d3316594b949b09c0f3e48ba94898c6f7116b36a74770561d331659002b8464559767b4ad0d9c033368726018e079f0c0a0fb88b59b53a3a434e998b2cb89dc1651686d399b40039300cf874cc59647da1af9b3e66d1c0f3e0c6f7116b36a747705616590027e0aaeab321eb00d1439091058d44da70007d04afb6381e1a00fc22d2c8b166d4e8e90d3ee3c3f98bb8b7c87c2c8af00144890ba8545a18ace04eb7282237f06e24e847909b43070736d387443692636b8bb8b77c65d9ed2009058dfba701a78c9083a662c8af2c996ffc83833e32ecf691d33165917bfe66d11272fa8947da93e32e961f80d4cf69551d331659712d7adb1dd1d8163ec4181c4a40e3d4a23ce11ed0e0d38e0498e15f003336b8b08925d9eb1893597ee9c058469e324e998b2ca88fb90112442c367b468fdb4383ccda7c001611a78c93a662cb2563fc18457f428fb8f91244ba70b4383ccda7c001611a78c93a662cb24efcb3293e16590d1ee0c0abf6174c1ecc5964603478af79d2b3a388471b67c76a92fa931c2c70da1c1b3666d1646c803e2f1a3be3943cd1b231e74bce2ded3a662c8d98eb8e91fa5f3662c8d916f2af8881d331646ca3473ba3c71977a4e998b23663944238c8cd1b231e74bc62f4bc2cc591b22f4c1acc591b2603468b018946e9c5c23983839b6dd380d39b2b2cc64a21b4931b5c5dc5bbe001d2746583450e424432ecf6916351309c4d8055ad236df234cc1c2510b898f0508df0880595418893) (p77Rp32 9 1166 32 0x240b46c715347432f27aa34ea850c889d2a938bd84c7621334e87426954b0360c8d4841e 0x7c94a542de2da001c3e42d3146c9138f944d58c800693a2ba52fa052a47e086804e8005c64a1c0ca1c9a0a21eba00107f123158418b178323abd1be53dc8fb791fe5365148f607c10a24281d9e9d250c83f892318ac233402004821e9360014a5ca391ec0d821409172424db904003a3b3d48504a1907f12463158466b51c5235c6d298b6526491e4b920225148f606c10a04883fa334fb79d090019d9a8eef5a8ea24208e65041057a87c1c0076447b47d2082bd43e0e1022592003245a8a9f6f3a2531699107f4539204001d89d182c68f15d0e849ec6263a96a603450e42441f0749dbeaae015102375c0c521c3f00354ae4659de901a28721220e162f03901a2e4edf8012a5e180d1439091070b1781c8c006dd2b1b3ac9b8032ffa3158487c989e0a48f92488b3bc6397244b5b5e6f0d3326b266481c94ab4c58ac150a9000c7bf0ca961721eb0aba542a4003545a92f9273fd12923062019212a155f90f5891f24911677004ffd8b1121a5892d02041951ea400327192b069291c17123d64916aea42e75c87ac147c2d2a0011a4c30b17c1d1c8c61d408805954188a4959df088dc890f58c456100172a910556e43d60900058b1585651952c001b075fc03))) (b 1262 (b 1230 (p77Rp32 9 1198 32 0x88c4526530974626852924c2316eef36acd0c97432ac2f6603cb9171d5e34e60aa8241d 0x37983bd528a83b885a8e40140024ed719a204287820980e0a002e828603145814c8820405001564c3263e63599ca1e028009b2a189414002e0e1e39300cb32188833a4c005d314c2616a189068a1c8488ec023818fae7e46004b41862217131e0a231192de0492a7d850226142800a94e181014002d45a52398126572767a747e9738c62b0a4817b29712493f1952c005e1d44561f447804516e57eb2839958bc70150fea9791858c23f340e7eff4b090a017517350d20801977b223d04767a975027424002a97fb36fbf5a88a17c64bef51a2849cfa858b9a8690400b910ccbdbf9910b61941cccbcba2c5e07003f7fa584bbd911e8248504ba81123b3d574450fd10d62f1fc51ae29cc809e03881ffc199548892318801588a0015072082bd458bc0e767a002a638005027e940930312d50b8ee2c5e073a12005c37393ae274961e8c56fccf68dfc1848542aa42a3ba12ded7a5ab2db21412d718c5602db2b2a32785c90d5aa2e7dbca8b401ec28552d32ce10ecf549fd19ae848faafd5486b468520d46d47545e29d298b4c8aa5a421d090fb7951686001390d6817e46128fa8bc579f0717240cdaa2d0c00192155a085c8b920214a594fb7a07dd17009e254650c83f892318ac233401a96395919b82543b00149578212ab429555cdc2295302aa04607225b81f787494320fe248c62b0831088a4ffb0a084b0a519536b91f82211f074adab0b6ae013c00292bfec28d6aacd6254daec07c1c47e0884b804f00094ae83acd2842) (p77Rp32 9 1230 32 0x651a48a29188589a8d64a1792290f0d57a9a0e13560a1b7065da188fa9604696a1f9cc29 0x276565d68e983a6260274cb0d9ed09a16434195168082918014d1321a048833a4c613af3aa8c5447111c980619d261ec8860500095c4312828005ca9e0a55867b0a044c28500114d4301a28721223b008e05de72c2a69c00fa66a6e181cdd7139338e0d14390911d80470e4736a1534e00ad2991967758bc0e6eb82c5f074500a003a5ea5fb7baa1f14ccf5021a0c2ce2954e1c07c144e0cdcfd1f160b48905d274860376010f8b91874dfcdec50e4244494cda9d1309c054d3805d5d43028004a527000e929005004cb8bc4caa654a2c08c1c553b4a08020280048a65b8726018394ca9e9bb9b906ec024b5200e9b70a0062baea443efa0e0e80b25813c092b050011f2779410760538bb3394581020914cb70e4c0300072739d30624ab66cc1a28721223b008e063eb9f8011f09b1541564a53b702279af86a2042c55294c261068a1c84883e0eec026e25f386a1895018fae7e9a9007231879a6480054ffa810d00861532615b897da862662c00f26b418aa6ae28721220e051987c982e6fa2738c7d7782648151022029ea9ca603450e424438113cc2b712f9c3f4c580350c4bd4c530985a86241a28721223b008e063eb9f918012ca9efa3e0e67d9a567b92998b3a261531989464e70c068a1c8488ec02380a006f7281ab031004050014c894d19744d0aa2ccbf5021a0c2a5c90145814ca83154c9c00e040500712d33e96e54401c140132fd4088430a106ccea5fa5db4dccdcc29007050012ccccf5021a010c299368950e4c032fbdca83b884)) (b 1294 (p77Rp32 9 1262 32 0x249630d9290ae44c415a8e6929d6ca851a5c0e2451d9a189118a412ea2502294c8c5443d 0x31ca217131e0a4e1b11231ba217131e0a1b184e1537ea8ec9ee2e9fff53a2c5639314232535d489e20cbc40b57c243ae1938cbf40aa940e5142b4067c1c6c14013fed7e953cdbcdfaa190346e8114c94d7520bbabdabac0130700509954e9af5f2b1b0eb864e32f8513ca114dbc11503fc502cffb5fa5515b67466ee7843a77c5ab09ede0a08a741a368455a4a6ba914c4301978d9182800f09851e96a1d34741e54a0a1900cf73124141a0d30b4168c14009525c8071094c64659dc2918006d2218583376cfb346cf73128d412505320c4170dd30a8cf158bc0e0a001ab5ce883154e9d01915fe494d7520b0960fd1f074f8af40b9b0eb864e32fd02cff85001e1335fa50a4393d6ad6a4dae82800784b0e7fd789270f098510b4a507c1d7c24446c3ae1938cbf402142e24e238bd3fe00784c28bda964f122236ba0a001e12c39ff5e249c3c261446d39014eaf4fdc0b86124e1d1b001e130a1ff2b3864fb921c05000a0715338ba85a34600bb3408a52afd85129c327dc200028fba4adf6003c2e48081465ff462b00c380a427cd67e616767c55a79c4a7bfe8f83a74539c59d51685ab382e93a41a2872122273c8a741a3433f24a6ba902800e8984e0633abb1a186014002d4ae6189414013a63d7d285899ad2a6ed9ed58f90d02069e39e129b6639850a004ac3c86814f585000dbedbf5995106749a7a67948b172169033a4d50040c613ae8414013ce770d90b48a802f8442e26309d73c14423ac4860500095e67155ec99afca961d93c312a02614382800fcfb3bf30a8c24eeb77b42b43c85d4010323070500154edb3184215dc3273c2918006) (p77Rp32 9 1294 28 0x60b660b1c5acd0e2ea88c59ef2656bb6e060b54a4a0589d110241c701e8d071 0x59b9bbcaf2a4f0c56125e36249ca4d18a51ace0a45a3b0052d0cdde579062b0950b8e4c032f4e07527d268c185670522d1d802fba56b558197888f838dbe04a92c28005e48d45845dda4430b046858a8ec62915ab0e7be6ef2bca92c5859eb3808a741a343078538c1a924d951686290c28017892728edddda9c2180cbd4926c31f0140142f584f62cf486f148e960e12e16b0688afe4cb0337795e41864c8742e381d48ea8b41400bc6c493850e31482504547305af36545ad068d0c18a3f280a0032b9d26e7e8f83b2bc931c09e078001880884a90e8ee917a05c30d89339a97edef42f477c4417c1cdc5331898e149a25499218040cbc44f0514826c483d9c00ed05cdbcdfc60f2a4851388e0b8aa5cdde57951f9051e80494d7522f5f061b126751db97123366904271a096912c11a1620620b86e7274c70c021ece00361c5ea3b67a8d0616016ba8ed51ca12d44888a241a91783880a2e325dc099a41205c3090d87b382801f9cbec280c4053abd3f67547302e186c49398446e0094f34fba6a171c0e2029d5e9fbbe12221d70c65f18f9c36c66c13aa3700632585fa3ecaf24f76430ea354f92817922fa338914f5a6a17201c29d5e9fbbe0c122236249c00c2237c66c13aba9a3115d56f9c36179001cf62268bd8f58ee8c482877ea59203b2bca86deb5b8e865be6f8318d510b8d8906458c68aca18cc98f050717b38488a5c820145ec7a4050f5adc7432df37c18c6a885c6c48322c63442c664c782838bd9c2445436f48aa74d42f45a6c019c448aab4d42e6c2ba1c019c4d14aa8d13d11da15eb3f902f50efd4b2407657950dd0c8037ca217131e0a5f1b0eb864d3b3da3412121d350b9b004e0f44a0c26a9e140c7ac82d060c885c4c782838bc0144343743f7c6c3ae1934ecf68cbdf061031fa217131e0a07001b12671d031da217131e0a5f061b1267195369a85c81783a05c30d8933800c)))))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 189 127 721 7 412=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zw zPay zsec:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h25:input8 zR zT zf zg1 zpi zs zzd)(h26:(zb>=0))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h31:((zl%2)=zf))(h32:(zs>=0))(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h48:input17 zY zx)(h49:input18 zY zx)(h50:input19 zY zx)(h51:input20 zU zY zZ)(h52:input21 zU zY zZ)(h53:input22 zU zY zZ)(h57:input23 zg1 zzd)(h58:(zP>=zd))(h59:((zP+zd)>=0))(h61:input30 zP zR zg zh zi zm ztheta)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h65:input24 zd zi zzd)(h66:(((ze+zo)+(2*zyy))>=0))(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h69:input26 ze zg zy zyy)(h70:input27 ze zg zy zyy)(h71:input34 ze zf zg1 zzd)(h72:input35 ze zf zg1 zzd)(h73:input28 ze zf zg1 zzd)(h74:input36 zP zd zf zy zyy zzd)(h75:input37 zP zd zf zy zyy zzd)(h76:input38 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h78:input40 zR zT zg1 zphi zzd)(h79:input41 zR zT zg1 zphi zzd)(h80:input42 zR zT zg1 zphi zzd)(h81:input43 zP zT zd zl zo zphi zyy zzd)(h82:input44 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h84:input46 zP zR zd zg zg1 zl zo zphi)(h85:input53 zP zR zd zg zg1 zl zo zphi)(h86:input47 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h90:((-((zx+zU)%2))<=zw))(h92:input54 zY zZ zg zw zx zyy)(h93:input55 zY zZ zg zw zx zyy)(h94:(((-(((zx+zU)+(zR-zT))%2))<=zw)\/(((zU-zY)-((zR-zT)%2))<=zw)))(h95:(((-(((zx+zY)+(zg-zyy))%2))<=zw)\/(((zU-zY)-((zg-zyy)%2))<=zw)))(h96:(((zR-zT)%32)=0))(h100:((zg1-(zg1%4))<=zsec))(h102:((((zg1-zzd)-((zg1-zzd)%4))+(2*zzd))<=zsec))(h103:(((((zphi-zT)-zzd)-(((zphi-zT)-zzd)%4))+(2*zzd))<=zsec))(h104:((((((-zs)-zT)-zzd)-((((-zs)-zT)-zzd)%4))+(2*zzd))<=zsec))(h105:((((zphi-zT)-zzd)%2)=0))(h106:input56 zH zP zR zd zi zk zl zo zs zw)(h107:input57 zP zR zT za zb zd zi zk zl zs zw zz)(h108:input58 zP za zb zi zk zl zo zs zw zz)(h110:input59 zP zR za zb zd zi zk zl zs zw zz)(h112:input60 zH zP zR za zb zi zk zl zo zs zw zz)(h113:(((((((((0+((-1)*zl))+(1*za))+((-1)*zd))+(1*zo))+((-1)*zz))+(2*zi))+(1*zP))+(5*zsec))>=0))(h114:input61 zH zP zR za zb zd zi zk zl zo zs zw zz)(h115:input62 zH zP zR za zb zi zk zl zo zs zw zz)(h116:(((((((((((((14*zk)-(5*zl))-(19*zs))+(7*za))+(6*zd))+(3*zo))-(7*zz))+(49*zi))+(12*zP))-(8*zR))+(6*zH))+(8*zw))>=0))
 :0<=((((((((((((0+(1*zk))+((-4)*zl))+(2*za))+(11*zd))+((-2)*zo))+((-2)*zz))+(12*zi))+(6*zP))+((-1)*zR))+(3*zT))+(2*zw))+(24*zsec)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zR-zT)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=((zg-zyy)/2)
 let zd30:ℤ:=(zY/2)
 let zd31:ℤ:=(((zx+zU)+(zR-zT))/2)
 let zd32:ℤ:=(((zx+zY)+(zg-zyy))/2)
 let zd33:ℤ:=((zR-zT)/32)
 let zd34:ℤ:=((zR-zT)/64)
 let zd35:ℤ:=(zg1/2)
 let zd36:ℤ:=(zzd/2)
 let zd37:ℤ:=(zg1/4)
 let zd38:ℤ:=((zg1-zzd)/2)
 let zd39:ℤ:=((zg1-zzd)/4)
 let zd40:ℤ:=(((zphi-zT)-zzd)/4)
 let zd41:ℤ:=((((-zs)-zT)-zzd)/4)
 let zd42:ℤ:=(((zphi-zT)-zzd)/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 9 0 275 atI).symm clauses derDB thDB hot rpDB 189 127 721 7 412 cK (b 38 (b 19 (b 9 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (b 8 (l zh) (l zo))))) (b 14 (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (b 13 (l zk) (l zd2)))) (b 16 (b 15 (l zl) (l zm3)) (b 17 (l zf) (b 18 (l zzd) (l zd)))))) (b 28 (b 23 (b 21 (b 20 (l zQ) (l zg1)) (b 22 (l zR) (l zm4))) (b 25 (b 24 (l zpi) (l zm5)) (b 26 (l zm6) (b 27 (l zT) (l zs))))) (b 33 (b 30 (b 29 (l zm7) (l zm8)) (b 31 (l zb) (b 32 (l zm9) (l zm10)))) (b 35 (b 34 (l zd11) (l zH)) (b 36 (l zm12) (b 37 (l zd13) (l zyy))))))) (b 57 (b 47 (b 42 (b 40 (b 39 (l zx) (l zY)) (b 41 (l zU) (l zZ))) (b 44 (b 43 (l zd14) (l zd15)) (b 45 (l zexc) (b 46 (l zP) (l zd16))))) (b 52 (b 49 (b 48 (l zm17) (l zd18)) (b 50 (l zm19) (b 51 (l zd20) (l zd21)))) (b 54 (b 53 (l zm22) (l zm23)) (b 55 (l zm24) (b 56 (l zphi) (l zm25)))))) (b 67 (b 62 (b 59 (b 58 (l zd26) (l zw)) (b 60 (l zd27) (b 61 (l zd28) (l zd29)))) (b 64 (b 63 (l zd30) (l zd31)) (b 65 (l zd32) (b 66 (l zd33) (l zd34))))) (b 72 (b 69 (b 68 (l zPay) (l zd35)) (b 70 (l zd36) (b 71 (l zd37) (l zsec)))) (b 74 (b 73 (l zd38) (l zd39)) (b 75 (l zd40) (b 76 (l zd41) (l zd42)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row126 h83
 ·exact row172 h85
 ·exact row124 zg zg1
 ·change 0<=zR+((-1)*zT+(zx+(zU+(zw+((-2)*zd31)))))\/0<=zR+((-1)*zT+(zY+((-1)*zU+(zw+((-2)*zd27)))))\/False
  clear*-h94
  omega
 ·exact row127 h76
 ·exact row1 zT zf zpi zzd
 ·exact row17 za ze zi zm
 ·exact row120 h21
 ·exact row171 h92
 ·change 0<=(-1)*zg1\/0<=1+((-1)*zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row110 h30
 ·exact row20 h25
 ·exact row122 h82
 ·exact row123 h81
 ·exact row22 zR zT zg1 zzd
 ·exact row13 h53
 ·exact row108 h71
 ·exact row129 h78
 ·exact row109 h72
 ·exact row112 h70
 ·exact row121 h75
 ·exact row173 h93
 ·exact row24 h48
 ·exact row19 h30
 ·change (-1)*zg<0\/0<=zm9\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change (-1)+(zm9)<0\/(-1)*zg<0\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row213 h95
 ·exact row18 za ze zi zm
 ·exact row106 h30
 ·exact row16 za ze zi zm zo zyy
 ·exact row119 zh zi zm ztheta
 ·exact row8 za ze zi zm ztheta
 ·exact row113 h30
 ·exact row5 zm ztheta
 ·exact row6 za ze zh zi zm
 ·exact row7 za ze zh zi zm
 ·exact row117 h67
 ·change 0<=(-1)*zg\/0<=1+((-1)*zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·change 0<=(-1)*zg\/0<=(-1)+(zm9)\/False
  clear * -
  unfold zm9;split_ifs<;>omega
 ·exact row12 h69
 ·exact row15 h49
 ·exact row130 h80
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row115 h84
 ·exact row14 h68
 ·exact row118 h41
 ·exact row116 h79
 ·exact row128 h88
 ·exact row159 h86
 ·exact row11 h52
 ·exact row21 h51
 ·exact row10 zm ztheta
 ·exact row9 h21
 ·exact row23 h50
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·change (-1)*zg1<0\/0<=zm10\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row3 h73
 ·exact row4 h57
 ·exact row125 h43
 ·exact row107 h89
 ·exact row131 h87
 ·exact row111 h74
 ·exact row189 zg zyy
 ·exact row168 zg zg1
 ·exact row46 zm ztheta
 ·exact row36 zm ztheta
 ·exact row190 zR zT
 ·exact row133 zg zg1
 ·exact row28 zT zf zpi zzd
 ·exact row186 h106
 ·exact row179 h107
 ·exact row150 h63
 ·exact row29 zT zf zpi zzd
 ·exact row30 h23
 ·exact row166 h66
 ·exact row27 za ze zi zm
 ·exact row184 h110
 ·exact row178 zx
 ·change 0<=(-1)*zzd+((-1)*zT+(zphi+((-2)*zd42)))\/False
  clear * -
  omega
 ·change 0<=zzd+(zT+((-1)*zphi+(2*zd42)))\/False
  clear*-h105
  omega
 ·change 0<=zR+((-1)*zT+(zx+(zU+((-2)*zd31))))\/False
  clear * -
  omega
 ·change 0<=1+((-1)*zR+(zT+((-1)*zx+((-1)*zU+(2*zd31)))))\/False
  clear * -
  omega
 ·exact row42 za ze zh zi zm
 ·exact row32 za ze zi zm ztheta
 ·exact row151 h77
 ·exact row31 za ze zi zm ztheta
 ·exact row82 zR zT zg1 zzd
 ·exact row103 h65
 ·exact row66 za ze zi zm zo zyy
 ·exact row50 h38
 ·exact row60 zR zT zg1 zzd
 ·exact row162 zg1 zzd
 ·exact row161 h102
 ·change 0<=3+(zzd+(zT+(zs+(4*zd41))))\/False
  clear * -
  omega
 ·change 0<=(-2)*zzd+(zsec+((-4)*zd41))\/False
  clear*-h104
  omega
 ·change 0<=zg+((-1)*zyy+(zx+(zY+((-2)*zd32))))\/False
  clear * -
  omega
 ·exact row40 h11
 ·exact row52 h20
 ·exact row141 za ze zi zm
 ·exact row170 zl
 ·exact row169 zh zi zm ztheta
 ·exact row176 h114
 ·exact row41 za ze zh zi zm
 ·exact row135 zh zi zm ztheta
 ·exact row38 zm
 ·exact row187 h112
 ·exact row51 h3
 ·exact row55 h22
 ·exact row140 za
 ·exact row37 h4
 ·change 0<=zh+((-2)*zd15)\/False
  clear * -
  omega
 ·exact row44 za ze zh zi zm
 ·exact row43 za ze zh zi zm
 ·exact row63 za ze zi zm
 ·exact row134 h36
 ·exact row39 zm ztheta
 ·exact row182 zY
 ·exact row175 zY
 ·exact row67 za ze zi
 ·exact row214 zY zg zx zyy
 ·exact row64 za ze zi
 ·exact row65 za ze zi zm
 ·exact row45 h9
 ·exact row81 h19
 ·exact row183 zg zyy
 ·exact row33 h13
 ·exact row157 zl
 ·exact row34 h31
 ·exact row47 h8
 ·exact row35 h31
 ·exact row26 za ze zi zm zo zyy
 ·change 0<=1+((-1)*zh+(2*zd15))\/False
  clear * -
  omega
 ·exact row69 h37
 ·exact row138 h58
 ·change 0<=2*zi+((-1)*zz+(za+(zo+((-1)*zl+((-1)*zd+(zP+(5*zsec)))))))\/False
  clear*-h113
  omega
 ·exact row58 za ze zi zm ztheta
 ·exact row57 h40
 ·exact row144 zh zi zm ztheta
 ·exact row145 h61
 ·exact row93 h6
 ·exact row49 h23
 ·exact row48 h24
 ·exact row99 h44
 ·exact row80 h18
 ·exact row68 h1
 ·exact row77 h7
 ·exact row78 h8
 ·exact row56 h20
 ·exact row88 h14
 ·exact row149 h59
 ·change 0<=49*zi+((-7)*zz+(7*za+(3*zo+(14*zk+((-5)*zl+(6*zd+((-8)*zR+((-19)*zs+(6*zH+(12*zP+(8*zw)))))))))))\/False
  clear*-h116
  omega
 ·exact row71 h45
 ·exact row75 h46
 ·exact row87 h47
 ·exact row196 zR zT
 ·exact row146 h35
 ·exact row91 h2
 ·exact row90 za
 ·exact row92 h4
 ·exact row54 h9
 ·exact row61 h19
 ·exact row53 zm ztheta
 ·exact row83 h26
 ·exact row85 h32
 ·exact row86 h45
 ·exact row137 zphi
 ·exact row139 h77
 ·exact row160 zT zphi zzd
 ·change 0<=(-2)*zzd+(zsec+((-4)*zd40))\/False
  clear*-h103
  omega
 ·exact row97 h12
 ·exact row94 h34
 ·exact row98 h44
 ·exact row95 h10
 ·exact row96 zm
 ·exact row70 h0
 ·exact row147 h42
 ·exact row59 h46
 ·exact row72 h47
 ·exact row185 h108
 ·exact row177 h115
 ·exact row79 h15
 ·exact row84 h28
 ·exact row180 zU zx
 ·exact row181 h90
 ·exact row204 h96
 ·exact row164 h100
 ·change 0<=(-1)+((-12)*zi+(2*zz+((-2)*za+(2*zo+((-1)*zk+(4*zl+((-11)*zd+(zR+((-3)*zT+((-6)*zP+((-2)*zw+((-24)*zsec))))))))))))\/False
  clear*-bad
  omega
 ·exact row74 h29
 ·exact row165 zg1
end Extra76f9
namespace Extra76gN
private def atI :ℕ:=0x410f7c9bbde3626c09092023e4788e91c2344648c11722c454891112204308590a212420839052082488088e11a3f47e0fb1f23e07b8f61ea3cc790f11de3ac738e61ca390710710de1b8328640ba168700df1bc1642c0570ac4c8290510a013c6e04e09a1306d8da09011c230d91ae1146b0420821001f83d0680cc1883005a0b01582a0520a0138240440840f01d1a834c0e01b0340640c0150280480881001c0340600b010018020d200600800800
private def atoms:At:=p77Pick p77GAt 11 7 0 128 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 7 0 128 atI
private def clauses:DB:=(b 71 (b 63 (b 59 (b 57 (b 56 (p77PickU 8 6 0 56 0xa0a2763e142826828452a4087254708c8eac06ccd234a842181c2a4088f4aab4b2121630002ef6024c4e5674040c1a1e202c329ad40a10f8) (l 0x340ce02)) (b 58 (l 0x2605c02) (l 0x310c202))) (b 61 (b 60 (l 0x2f00e02) (l 0x320c602)) (b 62 (l 0x2e8b802) (l 0x2c0ae02)))) (b 67 (b 65 (b 64 (l 0x300be02) (l 0x1184402)) (b 66 (l 0x661880303) (l 0x641880303))) (b 69 (b 68 (l 0x6a1880303) (l 0x1745f02)) (b 70 (l 0x2185802) (l 0x1284802))))) (b 79 (b 75 (b 73 (b 72 (l 0x681880303) (l 0x1785c02)) (b 74 (l 0x3a8e802) (l 0x3b8ec02))) (b 77 (b 76 (l 0x378dc02) (l 0x2007e02)) (b 78 (l 0x2489002) (l 0x902202)))) (b 83 (b 81 (b 80 (l 0x2285802) (l 0x368d802)) (b 82 (l 0xf03a02) (l 0xe03602))) (b 85 (b 84 (l 0x388e002) (l 0x398e402)) (b 86 (l 0x3c8f002) (l 0x2789c02))))))
private def derDB :DB:=let p:=p77Cl32 8 255;(b 151 (b 119 (p 87 32 0x1127e25ba4611cc25a8d3d511ff446406b3ae4f3e04d43e4c3e62143f1e1961b07ca62890fa1719f473010653b1f15c15287de11141358b726ed7c8e65be589f6c6307025392d0a33b12d089988ae0823132b02b905e181ab8ae0d3dbf1119d44c4223b49b6ac4604baf2e08ea5e1f0d0e5d1e1a1e36bc3404f9443741d3c3331b61c373aba3837103be0371595a1b0abab0d9997ad0dc8762c5e23b42c5e1bba3d6c344307850) (p 119 32 0xbe53ea6ff98e212d411c24b117bb4521970c2b01941a7521810bd2c50732c16c3298f29fae72d8ae90e4613143661f096287498ee08adfa8b794798c6094809cfa8aa37a779d159483bd3063e768cc0c7ba9e8fe29020b67dc2385cf4930754ffc5094a612c860c0df169578119c147be81ee4d45e498606f8b4ac45704f9470c26ac2918e12cc67464c4513c0f449957cc447dd140567f0c90439e13435cb2d911d83f8011c91e9b4963e0047182c6b048606bb90425e84eb784c50e615ffcd62a8208638209ecc208a6be630611518208b2820a2496c0c0c7ee18425895e3c98a0d70204dc9068c770772466668490db0c32d85b1c0c34eb1805410d735f39817ce4b3df68e6194749e4b14c148567fd297fc23d92a0891fa99fb3fad89eba988)) (b 183 (p 151 32 0x2002c7108e20cb186e3a440b448820ac061cb4415c18a0b8370171db811000942c63b8e06c9c6e38570549b30c1705746c8204f27cc0640545fc865b6fc330513c95828a501b7f259366e73e239e0d7eea266a022c02fe665be26d3eb627ba8207bc70820cc46656306b14e604e31842ae69530846569d671b461595f12f2cf46184003125f1118e45031e10505c37c18eedb1ff38252220000718219e59cc28418584ab2ffe42f2d4350538f7a5378ff20c1178a156820017fde33151129f97110158a79b5b19e44f964e30e400c6774446ecd40c1acb0d814df857d3b4a3a82cbf01f7c8bc34210dcb5047f944e39c8efc0b7913edb38c1057ff84b16316b21810c75825670c76042d79468ff9c56708465acc656a6a) (p 183 31 0x80427c0890e9061468a1427928286d830880b9ad7a3f62113020c0262782fc23ac02e09090eec08e081176c1329633974c881402f054594060912a274511c7840f0a01ae06010cae0a0136cd216962b82812c14161cd31c4238ca403b4470400e2e050cb19c575bfabfa2982287c84f0cb0d702f96c0c3c7ca0b1467049fac1878a60bd3333fda11ea545f98a0f0f106e)))
private def mkDB:DB:=b 87 (p77MapMask clauses) derDB
private def thDB:DB:=(b 119 (p77Rp32 5 87 32 0xdfbd06d673404357a94c925270a4210842a6a921 0x2e012027fe78009ffe01824001600aa388952a12a542611c0006818921405809c00340a0509020609304c1204) (b 151 (p77Rp32 7 119 32 0xb131932992ae476d7b7c281010a3c3cc55aa9c7762e9aadc76a50992 0x19bbb98b89f8000088998119bbb999999780001991affaa806aa826bfaaa802aa092db6cb3c0043609048db7ff2db0007c92c90366eee2ee7e00024ee2666046ffe5b60001b2cb6c6d7f55015005512d56eed54c4c488889555548bad77bdd6b19ce3588421096b595dbffb6db4000db634b6c9248001e49034b6c9248e000492354010c012a008600276333bb03110538b800151122da255ef7094a2594a15ae6f9aca5643d93ff21965925967805163764ffc90cb2d9e4028b637751fff33173370000073f3377323dd47ffcc5ccdd00001cfcc45dc8f531bbb311117191bb0015123ef58ffff9c639bc1f00000f8cef2aec11af7b80a51092bb94d332ca8a4d18c4051c4a669842415ffff6db71f0006db1b5ae096002480d731850000ac042) (p77Rp32 7 151 20 0x345b7d98756dc4cb1d5a78946a43b70aad1 0x9c0000abc002f840300421000010842008c0011548955488840414ac80800896d961f000241048dcdddc45cfc0004044cc088ddda9807b910180898089192db2c9e00200348dccdddddccdcc587c00084c4c8c96db2c9047001008d055431000120a806280264b6c3008e096080373377711111f3403333232255500000b22122012224b6c80072402080345ddc04cc4482c0440c4408edffdfe002392d81b99bbbb988f80008099811ccddddcc3c0004044cc8)))
private def hot:DB:=p77PickHot 8 4 0 16 0x744d3878776050403e3db33b5c424158
private def rpDB:DB:=(b 203 (p77Rp32 8 171 32 0x89342a7a5a14465f3eb59a0e2c270f174c723c131c182219225e2a320f791d26 0x4ec1f8ff84a45b28fa64d2ed34a81ae9f420a9d7cf1f601a4f1f338005e7baed0e8f8da8c41530ecc6a3120464ab53ce2d4620a9834624c91802d31851de620129872a2337fc2b307ec014620aca75f6d6a31056fb2918145d35b74baeb3d6ed544ad4f32347b0a310487b2817b8dfefabfbdde5d7755da1d1e8f600ab4988253841aa2b8062087aa180c410d77079da215cedb6b55a4c41215e55bb6d6a7991b23b715da1d1f6f01bb6c93add232900fcae0b9c6e10e5abd0a9380234498c001c25e0b1896195c4e2ecafa3d802deb666fba9e0878bfe3f5d9781034841acc562ec919e56a8f6007559b34e67d5e22c0faa2c037c5) (p77Rp32 8 203 11 0x98335546352f7822184579 0x2aa99d4ab6a7255eac054b2d92a763e8527a74a9d8f0d6ec8034de6ac5869747ab4b4202e96733bd1ead2d08099ea3756968403c6e7debab006e40dfb4cee6f229769a558693c780ee42df601332990a8e833f965d8693011c80c1db9546bd6cffa64d2ed34a80f))
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 87 56 84 4 43=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zP zphi zv zPay zsec:ℤ}(h0:(ze>=0))(h1:(ze<=1))(h2:(zi>=0))(h3:(zi<=ze))(h4:(zz=(za%2)))(h6:(za>=0))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h11:(zm<=(2*ztheta)))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h14:(zy>=0))(h15:(zy<=1))(h16:(zf>=0))(h17:(zf<=1))(h18:(zzd>=0))(h19:(zo=((2*zd)+zf)))(h20:(zQ=(zd+(2*zg1))))(h21:input4 zR za zi zm ztheta)(h22:input5 zR za zi zm ztheta)(h23:input6 za ze zh zi zm zpi)(h24:input7 zT zpi)(h26:(zb>=0))(h28:(zg>=0))(h29:(zg1>=0))(h30:input9 ze zf zg zg1 zy)(h34:(zH>=0))(h35:((zH+zi)<=1))(h37:input10 zT zi zk)(h38:input11 zR ze zpi)(h40:input12 zQ zR za ze zg zi zm zo ztheta)(h41:input29 zQ za ze zg zi zm)(h42:(zyy>=0))(h43:input13 zg zyy)(h44:input14 zH zR za zk zx)(h45:input15 zR zY za zg zl zo)(h49:input18 zY zx)(h57:input23 zg1 zzd)(h59:((zP+zd)>=0))(h61:input30 zP zR zg zh zi zm ztheta)(h63:input32 zP za zb zd zi zk zl zo zs zz)(h67:input33 za zd ze zg1 zi zm zo zyy)(h68:input25 ze zg zy zyy)(h72:input35 ze zf zg1 zzd)(h75:input37 zP zd zf zy zyy zzd)(h77:input39 zphi zs)(h80:input42 zR zT zg1 zphi zzd)(h82:input44 zP zT zd zl zo zphi zyy zzd)(h83:input45 zP zT zd zl zo zphi zyy zzd)(h84:input46 zP zR zd zg zg1 zl zo zphi)(h87:input48 zP zd zg zg1 zyy zzd)(h88:input49 zP zd zg zg1 zyy zzd)(h89:input50 zP zd zg zg1 zyy zzd)(h99:(((zg1-zzd)%8)=0))
 :0<=((((((((0+(1*zk))+((-2)*zs))+(1*za))+((-1)*zd))+(1*zo))+((-1)*zz))+(4*zi))+(1*zP)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=((zP+zd)/2)
 let zm17:ℤ:=(max 0 (((ztheta-((zm+1)/2))-zh)-zi))
 let zd18:ℤ:=(((max 0 (((ztheta-((zm+1)/2))-zh)-zi))+1)/2)
 let zm19:ℤ:=(min zg zg1)
 let zd20:ℤ:=(zo/2)
 let zd21:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm22:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm23:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm24:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zm25:ℤ:=(max 0 (-zphi))
 let zd26:ℤ:=((zx+zU)/2)
 let zd27:ℤ:=((zg-zyy)/2)
 let zd28:ℤ:=(zx/2)
 let zd29:ℤ:=(zY/2)
 let zd30:ℤ:=((zR-zT)/32)
 let zd31:ℤ:=((zR-zT)/64)
 let zd32:ℤ:=(zg1/8)
 let zd33:ℤ:=(zzd/8)
 let zd34:ℤ:=(zg1/16)
 let zd35:ℤ:=((zg1-zzd)/8)
 let zd36:ℤ:=((zg1-zzd)/16)
 let zd37:ℤ:=(((zphi-zT)-zzd)/16)
 let zd38:ℤ:=((((-zs)-zT)-zzd)/16)
 let zd39:ℤ:=(((zphi-zT)-zzd)/8)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 7 0 128 atI).symm clauses derDB thDB hot rpDB 87 56 84 4 43 cK (b 37 (b 18 (b 9 (b 4 (b 2 (b 1 (l ze) (l zi)) (b 3 (l zz) (l za))) (b 6 (b 5 (l zd0) (l zm)) (b 7 (l zd1) (b 8 (l zh) (l zo))))) (b 13 (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (l zk))) (b 15 (b 14 (l zd2) (l zl)) (b 16 (l zm3) (b 17 (l zf) (l zzd)))))) (b 27 (b 22 (b 20 (b 19 (l zd) (l zQ)) (b 21 (l zg1) (l zR))) (b 24 (b 23 (l zm4) (l zpi)) (b 25 (l zm5) (b 26 (l zm6) (l zT))))) (b 32 (b 29 (b 28 (l zs) (l zm7)) (b 30 (l zm8) (b 31 (l zb) (l zm9)))) (b 34 (b 33 (l zm10) (l zd11)) (b 35 (l zH) (b 36 (l zm12) (l zd13))))))) (b 55 (b 46 (b 41 (b 39 (b 38 (l zyy) (l zx)) (b 40 (l zY) (l zU))) (b 43 (b 42 (l zZ) (l zd14)) (b 44 (l zd15) (b 45 (l zexc) (l zP))))) (b 50 (b 48 (b 47 (l zd16) (l zm17)) (b 49 (l zd18) (l zm19))) (b 52 (b 51 (l zd20) (l zd21)) (b 53 (l zm22) (b 54 (l zm23) (l zm24)))))) (b 64 (b 59 (b 57 (b 56 (l zphi) (l zm25)) (b 58 (l zd26) (l zd27))) (b 61 (b 60 (l zv) (l zd28)) (b 62 (l zd29) (b 63 (l zd30) (l zd31))))) (b 69 (b 66 (b 65 (l zPay) (l zd32)) (b 67 (l zd33) (b 68 (l zd34) (l zsec)))) (b 71 (b 70 (l zd35) (l zd36)) (b 72 (l zd37) (b 73 (l zd38) (l zd39)))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row119 zh zi zm ztheta
 ·exact row107 h89
 ·exact row115 h84
 ·exact row126 h83
 ·exact row120 h21
 ·exact row10 zm ztheta
 ·exact row130 h80
 ·exact row125 h43
 ·exact row5 zm ztheta
 ·exact row15 h49
 ·exact row8 za ze zi zm ztheta
 ·exact row122 h82
 ·exact row128 h88
 ·exact row131 h87
 ·change 0<=(-1)*zg1\/0<=(-1)+(zm10)\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row113 h30
 ·exact row7 za ze zh zi zm
 ·exact row118 h41
 ·change (-1)+(zm10)<0\/(-1)*zg1<0\/False
  clear * -
  unfold zm10;split_ifs<;>omega
 ·exact row110 h30
 ·exact row106 h30
 ·exact row19 h30
 ·exact row6 za ze zh zi zm
 ·exact row14 h68
 ·exact row18 za ze zi zm
 ·exact row16 za ze zi zm zo zyy
 ·exact row121 h75
 ·exact row117 h67
 ·exact row109 h72
 ·exact row4 h57
 ·exact row132 zphi
 ·exact row144 zh zi zm ztheta
 ·exact row145 h61
 ·exact row50 h38
 ·exact row55 h22
 ·exact row47 h8
 ·exact row88 h14
 ·exact row33 h13
 ·exact row58 za ze zi zm ztheta
 ·exact row57 h40
 ·exact row83 h26
 ·exact row150 h63
 ·exact row140 za
 ·exact row146 h35
 ·exact row84 h28
 ·exact row94 h34
 ·exact row98 h44
 ·exact row86 h45
 ·exact row63 za ze zi zm
 ·exact row51 h3
 ·exact row137 zphi
 ·exact row139 h77
 ·exact row56 h20
 ·exact row67 za ze zi
 ·exact row44 za ze zh zi zm
 ·exact row54 h9
 ·exact row40 h11
 ·exact row79 h15
 ·exact row41 za ze zh zi zm
 ·exact row147 h42
 ·change 0<=(-1)*zzd+(zg1+((-8)*zd35))\/False
  clear * -
  omega
 ·exact row64 za ze zi
 ·exact row65 za ze zi zm
 ·exact row141 za ze zi zm
 ·exact row77 h7
 ·exact row78 h8
 ·exact row80 h18
 ·exact row70 h0
 ·exact row148 h17
 ·change 0<=zzd+((-1)*zg1+(8*zd35))\/False
  clear*-h99
  omega
 ·exact row68 h1
 ·exact row49 h23
 ·exact row48 h24
 ·exact row74 h29
 ·exact row69 h37
 ·exact row91 h2
 ·exact row92 h4
 ·exact row95 h10
 ·exact row96 zm
 ·exact row97 h12
 ·exact row136 h16
 ·exact row81 h19
 ·exact row149 h59
 ·exact row151 h77
 ·exact row90 za
 ·exact row93 h6
 ·change 0<=(-1)+((-4)*zi+(zz+((-1)*za+((-1)*zo+((-1)*zk+(zd+(2*zs+((-1)*zP))))))))\/False
  clear*-bad
  omega
end Extra76gN
namespace Extra76gZ
private def atI :ℕ:=0x80900e0140155aab0488fe0ea1d03586a0c21782e0df09e3746e04e0841001f82905009c0f81e1a80680c81802a0500880f01c03001801
private def atoms:At:=p77Pick p77GAt 11 6 0 40 atI
private def pa:RArray P77PA:=p77Pick p77GPA 11 6 0 40 atI
private def clauses:DB:=(b 32 (b 31 (p77PickU 7 5 0 31 0xa3214f011634103081838c2c408922854b98346cfa246912a64e) (l 0x1084002)) (b 33 (l 0x781c02) (b 34 (l 0xe83802) (l 0x481002))))
private def derDB :DB:=let p:=p77Cl32 7 127;(p 35 16 0x9c165c984c882a0eeb10d4f82c2cba80fe5b3493ccd7a0915151129070842f08633192a09991f19351925010842b18675092a09461aac391d41a439151921014465b0989fd492058cf0145c49f9480a88aed20ac8988a9e8)
private def mkDB:DB:=b 35 (p77MapMask clauses) derDB
private def thDB:DB:=(p77Rp32 8 35 10 0xbeffa5c1dca7b6f06e15 0x6f8014a2d3d39ba9a9a9a9a99584299594949b8a0a1b9ba187010d114c532645314c530a41b36c2c92cdb06c1b14c290a4290dc0d1144552980148d8d94868d958445958686868686868d8da14c00290d86c9c1bab88a3e2b068341a29068341a1b0d8ad2a6001486c364e0686c360d9d88a762b0686c1a0d068341a0d068ad2a60149b366c69b363516f563468d1a3468d1a2041d16005236a6a61aa6a65244561a52525252521a1a101085ac02533b345a2453e9f47c7d229f4ae29149147c3e341f47c452284422959929194a5116a109442214410956c002)
private def hot:DB:=p77PickHot 6 4 0 16 0xbaba689e69648dfb6a8ac860
private def rpDB:DB:=(p77Rp32 6 45 6 0xc38726759 0xd231d0440288b0630b0be40289a040285b86f10081e0102b0b88d384)
private theorem cK:p77CheckAll pa mkDB clauses thDB hot rpDB 35 31 10 4 6=true:=by decide +kernel
theorem cut {ze zi zz za zm zh zo zy ztheta zg zk zl zf zzd zd zQ zg1 zR zpi zT zs zb zH zyy zx zY zU zZ zexc zv:ℤ}(h1:(ze<=1))(h3:(zi<=ze))(h7:(zh>=(-zi)))(h8:input1 za zh zo zy)(h9:(ztheta=(zo+(2*zg))))(h10:(zm>=0))(h12:input2 zi zk zm)(h13:input3 zi zl zm ztheta)(h17:(zf<=1))(h19:(zo=((2*zd)+zf)))(h22:input5 zR za zi zm ztheta)(h26:(zb>=0))(h28:(zg>=0))(h34:(zH>=0))(h35:((zH+zi)<=1))(h36:(zH<=ze))(h37:input10 zT zi zk)(h42:(zyy>=0))(h45:input15 zR zY za zg zl zo)(h46:input16 zR zT zU za zg zo)(h47:(zZ=((((zo+zg)+zyy)-za)-zR)))(h52:input21 zU zY zZ)(h59:(zy=zf))(h71:input27 ze zg zy zyy)(h75:(((zR+zT)-((zR+zT)%2))<=zv))(h82:((((((1*zk)+(2*zo))+(4*zi))-(2*zT))+(2*zv))>=0))(h86:((((((((((0+(1*zk))+((-1)*zd))+(2*zo))+(1*zz))+(4*zi))+((-1)*zb))+(1*zyy))+((-2)*zT))+(2*zv))>=0))(h87:((((((((((((28*zk)+(14*za))-(70*zd))+(56*zo))-(42*zz))+(142*zi))-(2*zb))+(14*zyy))+(35*zH))-(56*zT))+(56*zv))>=0))
 :0<=(((((((0+(1*zk))+((-1)*zd))+(2*zo))+(4*zi))+(1*zyy))+((-2)*zT))+(2*zv)):=by
 by_contra! bad
 let zd0:ℤ:=(za/2)
 let zd1:ℤ:=((((za+ze)-zi)-zm)/2)
 let zd2:ℤ:=((zm+1)/2)
 let zm3:ℤ:=(max 0 ((2*zm)-ztheta))
 let zm4:ℤ:=(min ((zm+1)/2) (ztheta-zm))
 let zm5:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zm6:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zm7:ℤ:=(max ((-zzd)-zR) ((-zg1)-zT))
 let zm8:ℤ:=(max (zpi-(4*zzd)) ((-zf)-(4*zT)))
 let zm9:ℤ:=(if (zg>0) then 1 else 0)
 let zm10:ℤ:=(if (zg1>0) then 1 else 0)
 let zd11:ℤ:=(zl/2)
 let zm12:ℤ:=(max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))
 let zd13:ℤ:=(((max 0 ((((ztheta-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zd14:ℤ:=(zh/4)
 let zd15:ℤ:=(zh/2)
 let zd16:ℤ:=(zo/2)
 let zd17:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zm18:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zm19:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zm20:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zd21:ℤ:=((zR+zT)/2)
 let zd22:ℤ:=(zU/2)
 refine p77Close atoms pa (p77MapAt_pick p77GAt 11 6 0 40 atI).symm clauses derDB thDB hot rpDB 35 31 10 4 6 cK (b 26 (b 13 (b 6 (b 3 (b 1 (l ze) (b 2 (l zi) (l zz))) (b 4 (l za) (b 5 (l zd0) (l zm)))) (b 9 (b 7 (l zd1) (b 8 (l zh) (l zo))) (b 11 (b 10 (l zy) (l ztheta)) (b 12 (l zg) (l zk))))) (b 19 (b 16 (b 14 (l zd2) (b 15 (l zl) (l zm3))) (b 17 (l zf) (b 18 (l zzd) (l zd)))) (b 22 (b 20 (l zQ) (b 21 (l zg1) (l zR))) (b 24 (b 23 (l zm4) (l zpi)) (b 25 (l zm5) (l zm6)))))) (b 39 (b 32 (b 29 (b 27 (l zT) (b 28 (l zs) (l zm7))) (b 30 (l zm8) (b 31 (l zb) (l zm9)))) (b 35 (b 33 (l zm10) (b 34 (l zd11) (l zH))) (b 37 (b 36 (l zm12) (l zd13)) (b 38 (l zyy) (l zx))))) (b 46 (b 42 (b 40 (l zY) (b 41 (l zU) (l zZ))) (b 44 (b 43 (l zd14) (l zd15)) (b 45 (l zexc) (l zd16)))) (b 49 (b 47 (l zd17) (b 48 (l zm18) (l zm19))) (b 51 (b 50 (l zm20) (l zd21)) (b 52 (l zv) (l zd22))))))) ?_
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·exact row5 zm ztheta
 ·exact row11 h52
 ·exact row10 zm ztheta
 ·exact row112 h71
 ·exact row68 h1
 ·exact row33 h13
 ·exact row71 h45
 ·exact row95 h10
 ·exact row62 h59
 ·exact row51 h3
 ·exact row148 h17
 ·exact row61 h19
 ·exact row77 h7
 ·exact row78 h8
 ·exact row45 h9
 ·exact row96 zm
 ·exact row97 h12
 ·exact row81 h19
 ·exact row134 h36
 ·exact row55 h22
 ·exact row83 h26
 ·exact row84 h28
 ·exact row94 h34
 ·exact row146 h35
 ·exact row69 h37
 ·exact row147 h42
 ·exact row59 h46
 ·exact row72 h47
 ·exact row101 h59
 ·exact row211 zR zT
 ·change 0<=(-2)*zd21+(zv)\/False
  clear*-h75
  omega
 ·change 0<=4*zi+(2*zo+(zk+((-2)*zT+(2*zv))))\/False
  clear*-h82
  omega
 ·change 0<=4*zi+(zz+(2*zo+(zk+((-1)*zd+((-2)*zT+((-1)*zb+(zyy+(2*zv))))))))\/False
  clear*-h86
  omega
 ·change 0<=142*zi+((-42)*zz+(14*za+(56*zo+(28*zk+((-70)*zd+((-56)*zT+((-2)*zb+(35*zH+(14*zyy+(56*zv))))))))))\/False
  clear*-h87
  omega
 ·change 0<=(-1)+((-4)*zi+((-2)*zo+((-1)*zk+(zd+(2*zT+((-1)*zyy+((-2)*zv)))))))\/False
  clear*-bad
  omega
end Extra76gZ
end ProximityPrize.SubmissionBinaryLower.ubP.Trace75
set_option Elab.async false
set_option linter.all false
set_option linter.all false
set_option linter.all false
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000
