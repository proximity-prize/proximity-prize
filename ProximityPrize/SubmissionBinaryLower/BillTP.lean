import ProximityPrize.SubmissionBinaryLower.P6Global74
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000
namespace ProximityPrize.SubmissionBinaryLower.ubP.Trace75
open Int.Internal.Linear
open Lean (RArray)
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev a:=Expr.add
private abbrev k:=Expr.num
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private def packedWidth (lenBits:Nat):Nat->Nat->Nat
 | 0,_=>0
 | n+1,lengths =>
  lengths%(1 <<< lenBits) + packedWidth lenBits n (lengths >>> lenBits)
private def packedTree (read:Nat->Nat->Nat) (lenBits:Nat) :
    Nat->Nat->Nat->Nat->Nat->DB
  | 0,start,_,lengths,data =>
    l (read start (data%(1 <<< (lengths%(1 <<< lenBits)))))
  | depth+1,start,width,lengths,data =>
    if width<=1 then
      l (read start (data%(1 <<< (lengths%(1 <<< lenBits)))))
    else
      let left:=width/2
      let right:=start+left
      b right (packedTree read lenBits depth start left lengths data)
        (packedTree read lenBits depth right (width-left) (lengths >>> (lenBits*left))
          (data >>> packedWidth lenBits left lengths))
private def packedRow (read:Nat->Nat->Nat) (start width lenBits lengths data:Nat):DB :=
 packedTree read lenBits 6 start width lengths data
private def expandDigits (fromBits toBits n d:Nat):Nat :=
 Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0) (fun _ ih d=>Nat.add (Nat.mod d (Nat.shiftLeft 1 fromBits)) (Nat.shiftLeft (ih (Nat.shiftRight d fromBits)) toBits)) n d
private def orderedLit (pivot index:Nat):Nat :=
 Bool.rec (motive:=fun _=>ℕ) (Nat.mul 2 (Nat.sub index pivot)) (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub pivot index) 1)) 1) (Nat.blt index pivot)
private def expandGaps (pivot digits n c d:Nat):Nat :=
 Nat.rec (motive:=fun _=>ℕ→ℕ→ℕ) (fun _ _=>0) (fun _ ih c d=>Nat.add (orderedLit pivot c) (Nat.shiftLeft (ih (Nat.add c (Nat.mod d (Nat.shiftLeft 1 digits))) (Nat.shiftRight d digits)) 10)) n c d
private def lg2 (n:Nat):Nat :=
 Nat.rec (motive:=fun _=>ℕ→ℕ→ℕ) (fun _ r=>r) (fun i ih n r=>Bool.rec (motive:=fun _=>ℕ) (ih (Nat.shiftRight n (Nat.pow 2 i)) (Nat.add r (Nat.pow 2 i))) (ih n r) (Nat.beq (Nat.shiftRight n (Nat.pow 2 i)) 0)) 11 n 0
private def readClause (width countWidth:Nat) (_ data:Nat):Nat :=
 let count:=data % (1 <<< countWidth)
 let record:=data >>> countWidth
 let contents :=
  if record % 2=0 then
   let code:=record >>> 1
   expandDigits (lg2 code/count) 10 count code
  else
   let gapWidth:=(record >>> 1) % 16
   let code:=record >>> 5
   expandGaps (1 <<< (width-1)) gapWidth count (code % (1 <<< width)) (code >>> width)
 count + (contents <<< 8)
private def readWeight (_width countWidth theoryCount index data:Nat):Nat :=
 if index < theoryCount then data
 else
  let count:=data % (1 <<< countWidth)
  let code:=data >>> countWidth
  count + (expandDigits (lg2 code/count) 16 count code <<< 12)
private abbrev M0 (coeff:Int) (j:Nat):=m coeff (v j)
private abbrev M (coeff:Int) (j:Nat) (tail:Expr):=a (M0 coeff j) tail
private abbrev V (j:Nat) (tail:Expr):=a (v j) tail
private abbrev C (coeff:Int) (tail:Expr):=a (k coeff) tail
private abbrev G (j:Nat):=M0 (-1) j
private abbrev N (j:Nat) (tail:Expr):=a (G j) tail
private abbrev T (j:Nat) (tail:Expr):=M 2 j tail
namespace Bill80xuDgTTa0
private def atoms:At:=(b 75 (b 37 (b 18 (b 9 (b 4 (b 2 (b 1 (l (v 20)) (l (C 1 (M0 (-1) 20)))) (b 3 (l (v 25)) (l (V 20 (M0 (-1) 25))))) (b 6 (b 5 (l (v 8)) (l (v 0))) (b 7 (l (M (-1) 0 (V 20 (M0 (-1) 25)))) (b 8 (l (v 7)) (l (V 24 (v 25))))))) (b 13 (b 11 (b 10 (l (M (-1) 7 (M (-1) 24 (M 2 35 (v 39))))) (l (V 7 (V 24 (M (-2) 35 (M0 (-1) 39)))))) (b 12 (l (V 7 (M (-2) 10 (V 20 (M (-1) 25 (M0 (-1) 28)))))) (l (C 1 (M (-1) 7 (M 2 10 (M (-1) 20 (V 25 (v 28))))))))) (b 15 (b 14 (l (v 28)) (l (M 4 22 (M (-1) 28 (M0 2 35))))) (b 16 (l (M 2 11 (M0 (-1) 28))) (b 17 (l (M (-2) 11 (M 2 25 (v 26)))) (l (v 39))))))) (b 27 (b 22 (b 20 (b 19 (l (C 1 (M0 (-1) 39))) (l (v 21))) (b 21 (l (C 1 (M0 (-1) 21))) (l (v 41)))) (b 24 (b 23 (l (M 2 9 (V 21 (M0 (-1) 35)))) (l (M (-2) 9 (M (-1) 21 (v 35))))) (b 25 (l (M (-1) 2 (V 9 (M0 2 23)))) (b 26 (l (V 2 (M (-1) 9 (M0 (-2) 23)))) (l (V 20 (M (-4) 25 (M (-4) 28 (v 33))))))))) (b 32 (b 29 (b 28 (l (M (-1) 7 (V 24 (M (-2) 25 (M (-2) 28 (v 33)))))) (l (M (-1) 7 (M (-3) 25 (v 34))))) (b 30 (l (M (-1) 33 (v 34))) (b 31 (l (C 1 (M 4 4 (v 34)))) (l (v 22))))) (b 34 (b 33 (l (v 23)) (l (V 4 (M 3 25 (v 26))))) (b 35 (l (C 1 (M 4 3 (M (-1) 20 (v 34))))) (b 36 (l (v 29)) (l (C 1 (M (-2) 12 (v 29)))))))))) (b 56 (b 46 (b 41 (b 39 (b 38 (l (V 2 (V 3 (V 7 (V 12 (M (-1) 22 (M0 (-1) 35))))))) (l (v 40))) (b 40 (l (M 4 0 (M (-4) 3 (M (-2) 7 (V 26 (M0 (-2) 38)))))) (l (M (-4) 0 (M 4 3 (M 2 7 (M (-1) 26 (M0 2 38)))))))) (b 43 (b 42 (l (M (-4) 3 (M (-2) 6 (M (-2) 7 (M 2 22 (M (-1) 27 (v 35))))))) (l (M 4 3 (M 2 6 (M 2 7 (M (-2) 22 (V 27 (M0 (-1) 35)))))))) (b 44 (l (M (-2) 3 (V 4 (M (-1) 7 (M 2 22 (V 35 (M0 (-1) 37))))))) (b 45 (l (M 2 3 (M (-1) 4 (V 7 (M (-2) 22 (M (-1) 35 (v 37))))))) (l (M (-4) 13 (v 24))))))) (b 51 (b 48 (b 47 (l (C 3 (M 4 13 (M0 (-1) 24)))) (l (M (-2) 14 (v 35)))) (b 49 (l (C 1 (M 2 14 (M0 (-1) 35)))) (b 50 (l (V 9 (V 25 (M0 2 41)))) (l (V 20 (V 35 (M0 2 40))))))) (b 53 (b 52 (l (C 1 (V 7 (M (-2) 15 (M 3 20 (M0 (-3) 25)))))) (l (M (-1) 7 (M 2 15 (M (-3) 20 (M0 3 25)))))) (b 54 (l (V 11 (M 2 20 (M (-1) 25 (M0 (-1) 30))))) (b 55 (l (C 1 (M (-1) 7 (M (-1) 30 (v 31))))) (l (v 31))))))) (b 65 (b 60 (b 58 (b 57 (l (V 20 (M (-1) 32 (V 35 (M0 2 40))))) (l (V 1 (M0 (-1) 9)))) (b 59 (l (V 1 (v 9))) (l (C 1 (M (-1) 7 (M0 2 16)))))) (b 62 (b 61 (l (M 3 1 (M (-6) 8 (M 11 9 (M 2 16 (M 28 25 (M 6 26 (M (-4) 27 (M (-4) 35 (M0 (-2) 36)))))))))) (l (V 3 (M (-1) 4 (M0 (-2) 17))))) (b 63 (l (M (-1) 3 (V 4 (M0 2 17)))) (b 64 (l (M (-2) 18 (V 37 (v 38)))) (l (M 2 18 (M (-1) 37 (M0 (-1) 38)))))))) (b 70 (b 67 (b 66 (l (V 3 (M (-1) 4 (M0 (-4) 19)))) (l (M (-1) 3 (V 4 (M0 4 19))))) (b 68 (l (C (-1) (M (-1) 1 (V 9 (M (-1) 16 (M (-4) 25 (M (-1) 26 (M (-1) 35 (M0 2 36))))))))) (b 69 (l (V 7 (M (-1) 24 (M 2 25 (M 2 28 (M0 (-1) 33)))))) (l (M (-1) 20 (M 4 25 (M 4 28 (M0 (-1) 33)))))))) (b 72 (b 71 (l (V 7 (M 3 25 (M0 (-1) 34)))) (l (V 33 (M0 (-1) 34)))) (b 73 (l (M (-1) 7 (M (-1) 11 (M (-1) 20 (M 2 22 (V 25 (M (-1) 29 (v 35)))))))) (b 74 (l (M0 (-1) 29)) (l (M0 (-1) 22))))))))) (b 113 (b 94 (b 84 (b 79 (b 77 (b 76 (l (M 2 2 (V 7 (V 20 (M (-1) 25 (M0 (-1) 28)))))) (l (M0 (-1) 40))) (b 78 (l (v 6)) (l (V 6 (M0 (-1) 38))))) (b 81 (b 80 (l (M0 (-1) 6)) (l (M0 (-1) 38))) (b 82 (l (M0 (-1) 36)) (b 83 (l (M0 (-1) 5)) (l (M (-1) 5 (M0 (-1) 36))))))) (b 89 (b 86 (b 85 (l (M (-1) 11 (M (-2) 20 (V 25 (v 30))))) (l (M (-1) 15 (v 30)))) (b 87 (l (M (-1) 20 (V 32 (M (-1) 35 (M0 (-2) 40))))) (b 88 (l (M (-1) 31 (v 32))) (l (M0 (-1) 28))))) (b 91 (b 90 (l (M 2 2 (V 7 (V 20 (M (-1) 25 (M (-1) 28 (M (-1) 32 (M0 2 40)))))))) (l (M (-2) 1 (M 2 9 (V 21 (M0 4 40)))))) (b 92 (l (V 21 (M (-1) 39 (M 4 40 (M0 (-4) 41))))) (b 93 (l (M (-1) 3 (V 5 (M0 (-1) 41)))) (l (M (-1) 4 (V 5 (M0 (-1) 23))))))))) (b 103 (b 98 (b 96 (b 95 (l (V 1 (M 2 4 (M (-2) 5 (M (-1) 9 (M0 (-2) 40)))))) (l (V 1 (M 2 4 (M (-1) 9 (V 27 (V 35 (M0 (-2) 41)))))))) (b 97 (l (M (-1) 1 (M (-2) 3 (V 9 (M 2 23 (M (-1) 27 (M0 (-1) 35))))))) (l (M (-2) 5 (M (-2) 22 (M 2 23 (M (-1) 27 (M0 (-1) 35)))))))) (b 100 (b 99 (l (M (-1) 1 (M (-2) 3 (M 2 5 (V 9 (M0 2 22)))))) (l (M 2 5 (M 2 22 (M (-2) 23 (V 27 (v 35))))))) (b 101 (l (C (-1) (v 39))) (b 102 (l (M0 (-1) 20)) (l (C (-1) (v 21))))))) (b 108 (b 105 (b 104 (l (M0 (-1) 23)) (l (v 16))) (b 106 (l (V 9 (v 21))) (b 107 (l (v 35)) (l (C (-1) (v 11)))))) (b 110 (b 109 (l (C 1 (M (-1) 15 (V 20 (M (-1) 25 (v 35)))))) (l (v 3))) (b 111 (l (V 0 (V 18 (M (-1) 19 (M (-1) 22 (M 2 25 (V 26 (M (-1) 38 (v 40))))))))) (b 112 (l (C (-1) (M (-2) 0 (M 4 3 (M (-1) 4 (M 2 7 (M 2 18 (M (-2) 19 (V 20 (M (-2) 22 (V 25 (M0 2 40)))))))))))) (l (M (-1) 12 (v 29))))))))) (b 132 (b 122 (b 117 (b 115 (b 114 (l (C (-1) (V 0 (M (-1) 4 (M (-1) 18 (M (-1) 22 (M (-1) 25 (v 37)))))))) (l (V 1 (M (-1) 9 (v 14))))) (b 116 (l (C 1 (M 4 4 (V 17 (M (-1) 20 (v 34)))))) (l (C 2 (M0 (-1) 35))))) (b 119 (b 118 (l (C (-2) (v 9))) (l (C (-1) (v 25)))) (b 120 (l (M (-2) 3 (M 3 4 (M (-1) 5 (M (-1) 6 (M (-1) 7 (V 23 (M 2 25 (M (-1) 27 (M0 3 28)))))))))) (b 121 (l (C (-8) (v 7))) (l (C (-4) (v 16))))))) (b 127 (b 124 (b 123 (l (M 3 4 (V 20 (M (-1) 25 (M (-1) 28 (v 33)))))) (l (V 10 (M0 (-1) 20)))) (b 125 (l (C (-2) (V 4 (V 5 (M (-1) 8 (V 9 (M 4 25 (V 26 (V 36 (V 40 (M0 (-1) 41))))))))))) (b 126 (l (C 1 (v 3))) (l (M (-1) 0 (V 3 (V 25 (v 35)))))))) (b 129 (b 128 (l (C 3 (v 4))) (l (C (-4) (M (-1) 3 (M0 3 19))))) (b 130 (l (V 3 (V 4 (M (-1) 9 (V 11 (V 16 (M (-1) 22 (V 25 (v 28))))))))) (b 131 (l (M (-3) 0 (M 2 3 (M (-1) 18 (V 22 (M (-1) 25 (M (-1) 26 (M 2 35 (M0 2 38))))))))) (l (C (-1) (M (-6) 0 (M 4 3 (V 7 (M (-2) 18 (M 2 22 (M (-2) 25 (M (-2) 26 (M 2 35 (M0 4 38)))))))))))))))) (b 141 (b 136 (b 134 (b 133 (l (V 9 (M (-1) 15 (V 20 (M (-1) 25 (v 40)))))) (l (C (-1) (M 2 0 (M (-2) 3 (M (-1) 7 (M (-1) 17 (V 20 (V 25 (V 26 (M0 (-1) 38))))))))))) (b 135 (l (M0 (-1) 19)) (l (C (-2) (M (-1) 4 (M (-1) 14 (M (-4) 25 (M (-1) 26 (v 36))))))))) (b 138 (b 137 (l (M (-1) 13 (v 24))) (l (M (-1) 7 (V 16 (V 25 (v 35)))))) (b 139 (l (C (-1) (M (-2) 0 (M 2 3 (V 7 (V 9 (M (-2) 25 (M (-1) 26 (M (-1) 35 (V 36 (v 38))))))))))) (b 140 (l (C 1 (M0 (-1) 7))) (l (C (-1) (v 16))))))) (b 146 (b 143 (b 142 (l (V 4 (M (-1) 10 (V 16 (M 2 22 (V 25 (v 35))))))) (l (M (-1) 7 (V 15 (M (-2) 20 (M0 2 25)))))) (b 144 (l (V 4 (M (-1) 10 (V 16 (V 20 (M 2 22 (v 35))))))) (b 145 (l (M0 (-1) 12)) (l (V 1 (M (-1) 8 (M 3 9 (V 16 (M 8 25 (M 2 26 (M (-1) 27 (M (-1) 35 (M0 (-1) 36))))))))))))) (b 148 (b 147 (l (C (-1) (V 1 (M (-1) 9 (M (-1) 14 (v 35)))))) (l (C 1 (M (-1) 7 (V 13 (M 2 16 (V 25 (M0 (-1) 39)))))))) (b 149 (l (M 2 0 (V 2 (M (-2) 3 (M 3 4 (M (-1) 15 (M 3 20 (M (-2) 25 (V 26 (M (-2) 28 (V 33 (M0 (-1) 38)))))))))))) (b 150 (l (M 4 0 (M 2 2 (M (-4) 3 (M 2 4 (M (-2) 15 (M 5 20 (M (-4) 25 (M 2 26 (M (-4) 28 (V 33 (M0 (-2) 38)))))))))))) (l (M (-1) 7 (V 16 (V 21 (V 25 (V 35 (M 2 40 (M0 (-2) 41))))))))))))))))
private def clauses :DB:=let p:=packedRow (readClause 10 5);(b 186 (b 93 (b 46 (p 0 46 4 0xeeeeeeeeeeeeeeddddddddddddddddccccccccbbbbaa97 0xda07601d607501d207401ce07301ca07201c607101c207001fc0fc07d03e01ec0f407903c01dc0ec07503a01cc0e407103801f81f01e81e01d81d01c81c01f03c0740e01e0701c0c1) (p 46 47 7 0x17d3cf3e9d3a74e5cb972e5cb972e5cb972e5cb972e5c78f1e3c70e1c3870e1c3870e1c3870e1c3870e 0x74f525cc4bc946c4c473c0cbea0e8dca89d22d27251311070f0327a0ee1e1f373f280c4e766650189c995ca031329959006271b102e16005bebc0b757016dad02d95805aeac0b5550169a942d25105a09e0b39341662502cb4a0592900b1d18162a202c3038407040e001fe07f01fa07e01f607d01f207c01ee07b01ea07a01e607901e207801de07701)) (b 139 (p 93 46 8 0xd68e3da08e46b2586a8558872b774faf9f8f8f978f8f8797a78f3f9f67376f872f1f7f47272f3727871f4f57471f 0x61f0786a1d0a813c9dd7673539853e592a93c86411789c12da4a2f8741da28740aece6a72c93d324d2097c1e7dff0c41a649ada1b0b83b9d0e813e9dd7673539648a4146b2dd8da470b83bd5027d2c93c8a8f4488c2acb02a28fc28f64f2181c02da1f077aa1d02775d9cd66ad539649e43458c45e2702b3d3c21aeaf389b5526716b309c1a0a873f9dd76735395ca2412f04439fceebb39a9cae51208942611761d813bceebb4f9545e270f93f5fe8777bb73a7434189251311cbec8a43007f215b427f61ddee5ce9e8544ac847c6c2c14efe50a892908f8d898893877977b973a79f553f2f2b2725211f1b131109ecda570eef8f76e74f3aa6a286824a262217d935b52a9e1ddf16edce9e85450d044c442fb36a57211c3bbe2ddb9d3cfaaa19f8988e3766d67e423dffbd187857fc5bb73a7574f994341cb05954bf50eef8b76e74f42a286824a262217d92a8fea1ddf16edce9e7d550cfc944c471bb33d1c3bbe3ddb9d3cda9a2a1a0c683f66d4aa18777c7bb73a79b534543418f8911ecda958a4bebaf0eef76e75edb52cf4f328683163e0359540aa7d7461ef6eecebdbdb6ada69d0e2cc4bc9d1a2c7c5d883f66d0ff5d18773b3af6f6dab69a799438b312f27bccf4ff1a30ef37e865e564e2a277867daa59c7c66a86f9c3e0ddb9d3cfaaa1928988e11bf58777bb73b3ada7438b312f271d059543e87b1e6a022fcbc5dc3f875c3bbe0ddb9d3cfaaa19793e1029feec3533d8f8b07ec23d5d05b982799f514f40c5f23ab9b097938dd46599cb13c5a7a9a30eff76eacb4eb29f325f9c068781251c3ef6ec1c0b2aca883ed13dc838165594f4307da032bb10b06ce4a26220647587ec03) (p 139 47 8 0x6785468777773d734f7f8ea08f73a98f6a7fa02246a0b2dfb2afa9582246afbb85df3dbf3d1f9f377f578ecd8eb2a0 0x3ebc7b3a902d2aea2871223146626f543af576b356a9c9a43458c45ecd3b26899dcba250abb47e8c3e1dfddbad3cea9a8a1979585e6e721d187c1bfbb75a7db432f2bedcdce3ba30f877f774f36a7b68657da1f9c764875398bcbecd1b22689e576755390c820d0482c066757461dce8c847c6fb49eae8c3ddb9d3a1a09ec69b8d89e4471f89b55a2875d9cd4e43208f51e890880d147e2ad768a1d7ebb53a74a643208bc56271082d2a8f461efeedd5ce9e754d450cbcac2f373a551c55ead55da9c9e4320a2c5e2758998ab450ebf5da9d365327b6c8641178ac4eed07a552e8c3ddbab8d3a19ec69d9a9997d966e701a38dbdd0ebd5da9c869867255945f461efeedce9e6d4f6d0cafb43f3a54fc0e42875faece6a74d94c9631158843e1d02a551c8092930f1e7a9dd161d0b81c7c7232f543af576af36aa54e4320a2c3e01562a91c25ead7439dd7abb5499d4e4320a2c5e270fbb554ca4f15439dd7ebb53a74a64f219047a8f458bc56270e81c169a6d25406c62af55da9c9e4b24a44868b188bc4e1f03a49b4cf4aa7f5e18777bfbb73a79b534b93438b312f2b271ded95571575b450ebf5da9d42532790c822f1589c169e4aa58d1dc7a8f458742eed01938c1de2c1e28d1439cca22d660fd9d5877977b97369a79f554f2f2b270d09eda09403571373b95aa873daed4e4320a3d12150881cbeda6480d14a626f543aece6b356a9c868b188bc4ecf3b1373b550e7b5d9cd5e7136aacd2a74c90c828f448540eda6480d14c624771284c22ed1b0ef2ef72e74f3eaa9e7e5e564e3a3626221a13db419006be201103bb4b6031a0fdb961f9e1deddeedce9d0d063e2474441fb76a5632293c7c5d88387c60de7d5d1877b77bb73a743418d07edda3f52cf1e73163f620fdb54560efe43a04eebb39a9cb24f219047a8d761f83c05fce743a0d027b3baece6ab359a54e59279047a8d10bb16c1e02e741a04f6592790d1e890a815928a3f017abf9ce833dabce26d559a5328f4485422ec64a293c1e1a8742a04eebb39a9d42592790c820b763691))) (b 279 (b 232 (p 186 46 8 0x17370f1f0f27170f1fd6b2d6bbbbf1b2cd971f4f2f377c462f7c469727774f46bb877f7c6af18e6aa07c57777c6f 0xfb5505f0ebbba79fc21ba40f52672c3ec03d3d497cf13a92a17401ced04d078ac2dced9439eceebb399a54e4f219051e891789c4a1308b6914be2ad3439dd86bf5da9d3a53219045e2b0382d34da01a793c4e22d96a21cf2b93a9a54e9f2a93c5e2b0983412a066a5006be04f568a1d86bf5da9c96494890d1631178ac3e07493354c7e37027ac850e7761afd76a72590d1631178ac3e1966a993c8e22f971b510e8160ae4eaa72ea7cae5528a64862f15894260961335ac09ead143aece6a7259252243458c45e1f03a499a954f0368a1d86bf5da9d3653259252243188bc56270f81c029207ad81c850ec35faed4e9b2992c622b1087c3a0543433d381f57461dce8c847c6c149deddda94e70bd4251311ec0f1b2d7aa1d7abb59ab54e43458c45e2b372c3badc4e13088147dedddae7660b95c75a2875eaed4e5126a2c622f139b8e1a51635658162e3e2ad568a1d86bf5da9d3a53218bc562705b390e0dfdddc09d187c3bfbba79b53db432b050fce3b2a9499c9e971a8843e4650f53393d2e431a8f92b950e793bae4ea6353a7caadb1f8bc421f0d8240acd53afa30f7f76e74f3aa6a286825642172a87461efeedce9e6d4f6d0d04ac143e54fc55aab931a9c9edb1789c421f0d814dc4a0ed1409dcb24f218f51a052f157abada2875faed4e9b2993c964948b6c868b188bc56270f8040a0f4ab58941da2813b9649e431ea3d12110280d147e3ef743af576a7219040a984a9774c31a28741afd76a74d94db643208ac0a0f4aa38ac35aa855da9c9edb219045e27029bd18775a32f211f1bedcd2ba9a30f72eac74fb65e423e37db9a7626d368a1d767539a9c86411ea345e6fd74f461eedd5ce9d0d062cbec4d) (p 232 47 8 0x57462f193757614f85471f17474f3f4f3f7c3d857c737c7c6a4f4f6a7c586a2b4f3f272f474f4f4747474f57574f2f 0x1f5e1bfbba79b938bed952b1575afd76a74f2547f5ddd3cfe10b8c4582f2efd3cced678de7e5d5bba799eddacfc92b1373b95aabb53a3db4c9451589bd576b356a9d16cf23137ab9daabb59abd56a74ca3db4cf649de7a799eddacfcac823734f421fb72c2f3ddd3ccf6ed67ca91bba7998f8bedcf958c27cfab774f1bdbb43eeece9e663e2fb73e549f3efd3ccf66d678f83c05fce75dacd4e9947bb1b4cf649b83bf976a746bb06c1e02e75dacd52a74ca3d54ec6d33d92760ef55dacd52a74ca3d16aa763699e6e0f017f39d76b355a9d32ec67b24cc1e02fe73aed66ab53a651eec67b24dc05fce75dacd5eab53a651eec67b24dc2e0efe73aed4e9965bb1b4cf2f0786aed4e997636928461f0786aed4e9f6d2508c2e0ee75daad4e9965bb1b4cf2f0b83bd576ab53a651e8b65bb1b4cf370b83b9d76a746b2dd8da270b83aed66af55a9d328f65b3cbc1176a7760983bd576b356a9d16cf23ebfd774f97d9143ee69fb3684dcd3cff66d0bdfbba799ecdacf9523bf774f338dd9b59f2a4f16ee9e7f1bb36b3f209effde2ddd3cce5ca91fac5bba7c6eccf9523f58b774f3f8dd99e471eee9e6e67b36b3e549e3ddd3cdccc7f66d67ca95f5bba7998f8becdacf952beb77675f574f33179e4e3e2ec7b3685)) (b 325 (p 279 46 7 0x1fcf573d3b78cddbcfd4f5bcf2f3e7d85fab5587f1e3e1c2d27d8b1ab53ff93f9f38e3e3611fcf9d8 0x3877f774f37b79c3e0ef55da9d329747b3c8c1d76a7468983b5576b353a651ecf234fb7d92a2756ee9f6fb2546c1daabb53b6d1e951f7f774f37b72a37569f6fb332546c55aabb53b6dd8cc4a918ac1e18d55da9db68f763312a5e0ed55da9d1e8a1beb7b774f172a35d30c5faed4e9b6da548edf68589a9d32976dbb528ca23135da9d32976dbb5944626bb53a652edb47bb5944fd6ee9e2ec45c4deabb59a9d32976da3ddaca2f137aaf576b353a651e8b76b34bc4deabd5dacd5aa745b349dfddd3edf6e6e70fc1bfbba7dbedcdce23877f774f37b7db9c4626f55dacd4e994ba3d9eca2b1589bd5aabb59a9d328b679589b6dda95650b89b554edb76a5594c823136aaed4edb76a5594c827136aaed4edb47bb52aca27137ab5576a76da3d16ed4ab28bc6deabb53a751e8b76b392aca2f7f774f3b9b9d2a3e37137ab5576a74db6d1e8b76a55946e2abf5da9d36db76a548c6deabb53a6db68f45bb59c9565198dbd57abb59a9d1e8b76b392aca337f774f37b7db9d2a47801c0e42bf5da9d36951f1c8cbd57abb59abd4e8b5615e607137aaf576b353a3d16ed67b3194662af570afd76a749a3d16ed6d254cc55eabb53a2d24da67a549) (p 325 47 7 0x79f1e9d397443d5cf7f19ea75e3f56af93dbcf4ebeba78c5e3b44ef5ed82e5db8f9e9dbcfb13decf 0x18f07eb1fd81e501ccf6e6e7099997cdcf139928162aa76607a007155da9d98262b0b6faf576a747b688faefdeddd3c5ed0f8ab7d7ebb53b69983e2ac35faed4eda1b774fb7982756ee9f22385cd8393c4e22bb53a6d32ed66b39285e3f1b7ac8586bf5da9d368b669793c8e22f95faed4e9976b099ace4a1b89bd576a74ca3d9c8a23eb7b774f179c3626a74dbb59ace4ab288dcd3f6e409df9becdacd17ebaf774f371f1771d92a577e6f6b304c0e42c35faed4e9b1f3d3817d75ef6eece9e2f388c55be9b6d33c5efed67ca098aaed36da67a546c4daabb53a3d14362ad55da9d36ec6d33d2a4e6f6c2ead185d5bba79bdbec1bc80fd75ef6eece9e662f389dedddae709a79997dbeccc1b155da9d32976dbb1984639197aaf576b353a2d584e5af55eaed66ad53a2c8cae3abd5da9d16362ad55faed4edb5c3388))))
private def wt :DB:=let p:=packedRow (readWeight 10 6 224);(b 230 (b 159 (b 124 (p 89 35 8 0x85654a393c4a39454e68481a502b132d45160d401f0f1b130e570d19251f0d2712220d 0x88437c5bc81081cf1c4ca28a4d360f10351450551823428318f0b44101610b2c21331142311048b56449368a4c1cd228a711852681e42165842662228420922d59124db450384489084c90cd21024224484234836624830930c3618c6c258c3304679a430b333c33122163163309262501ccd8cc4885b0c58ccf02650c9142583a560524a4452488398f18cf1898cccf0246cb07282c1091221092209048936d9072a0a105dc24aa82b20a8a114aa514ea515ca51c2ca0b9aa5050a48b25838da49207282a1489261071301c48924907282) (p 124 35 8 0x220d156f6a309613791f0a7717411b417343774aba43236d52155119283f1946133e22 0x111252441ca0a55505c2708b841f10409d87218124021788e2b85ce3b8441842388c2205cbcdbcce6f03a8cb2a1d4a84104103508ad431860619810c1a5541708b846208131d8704273a18121d01726c8ec27030e08770e70e706a672611827028c1a61241ce6e25cfcfc446212557a8152442848466866c123306224831208c61904320cc3782c211c0c6212222104c2241890d861860cc0660c33030a0d310d0a12190e630e42614a80e2a1403041c051c0318140c1e0c1c151512061811895491508c230c81360c31982d470c71c90ee1ce1c7b8aaaad41b1826198c0c6c633d82859554142442846684662c667012555505f28629340704828488c8eeee12555505198f1b1b18ce58c8246c83885090430aab041222892903)) (b 194 (p 159 35 8 0x4326382d1a2f4539403d1c453030132b18414139392b3c6b2633390d1c4965c6406d3d 0x884828c41122a110924c461481e124a48b291481d0948928920eb2ac82a51291a4930718c880cb044042305999b0cf1b099825834983618c31842e267866cc62c6612265940f3128162114144160922628924920722b4462894072aa0a228a492481d59581489090902424222122248484811221109224c88a8513103d9c4e44c2a1c81e2f66f16d83893222628514903c31830460c0c4041208108a010d24c454441c8c31189251039230c452489481ca0b269b60f3133c33663c13333098231866c486c3604631872785e02010212120502048b9200a0a0a7040702810a01020e006231d9e799db3cf6c0e630c3c27061b18c130c6318d20b1127644ccd38903) (p 194 36 8 0xe0e0e0e0e0e0a7a51616968bb5272360a1815133915152c15450e30171c9036332e33a2 0xda078c1de07701db07641e0702210410f042e2dbc2218c295a1205cc844a5cc55cd058484242446e388390837848c570613118631b0c30cc6218cc318660b8cc23186636186308c660c660b23088330aef0c1860f33046060c0c0c4b7b61878f18de1f26363631b3233331b60488621a8c208c3318c26084220c81648ad114a22503e06acac0a84c072aa0b133c33631636092aa82a1841d126228a241caaa0a1221286214141460968148ad118a2501f54d02d5b6c8391290110883114420212105660c1818195879230c44a88c40e46188c512481c31451b4920710d0318823213c1184924e182449ec18618c04c4294231830c906))) (b 301 (b 265 (p 230 35 8 0x1747a9220f2b2f223727672f0f372f0f270f0f15270e273f0e171f0e1f27471f0e1515 0x647802c82eb926f4a735b51122235d04f8291608557f1f910fd42a09eef228bd1293607010f1e0c888d811a84f42eb9277b0b47116001e3513d9a93bfc6c62274b5094e72f64f5de8f56a45f94dfb331695f913c02e281a2437d3522fc8df64ef84fe8170e0e1913a5a84c083840713f857d7c4af313ec1bd24f67889794af056efee541fe01bbf005764aed0fd41ba22f5877344ea6a12e49bd29cd69ebbd045c5bf803f00737685d14c2) (p 265 36 8 0x174f4646342b347c4f1758174f57170e0f270e5822170f1f270f857c170f1f3d150f3d22 0xda7005222be549c2c389cae0224d393a49d0f2eab07ac4964c94159c2e01e4a4b430a32716b022c99c0255e44929a9c02d5c528c93cbaac4e162484991279c06c9e925547ca5232bb808d6f0055613e325290a70b1207013abe00aaa4913e3e528f15dc046a5c97641379dc539af80ad47005c20e9c1d226b8f009ca0d46832ea409a712743dc04d44498b07a1460b400e7d2b803a9b634f3099d069b25430a3117111cad0d85c18cae5719d269ca1c4e8793cba928825cd445841b9a440b320e6113a43a58950c28c28aa37e7d0b280d26448491610e11a9227c1c3)) (b 336 (p 301 35 8 0x17df0e580f58df190f173d173d2758584f61173458b2277317856a34731f734f0f3d17 0x1d4e00b0c2531d9653a214a986aa093cba929c91684827bace9447245029ac7203269c8e24ea3b40a14b7013d306e22bb918851a4a71cae026d0a3d20a0cf89b368c52a293e653962390af4364b20d445a1209eec49d1b0ba20f3b802b30934429b2dc0372b802ce6644fa0b89ca36ef0f97804934e4e9273d8bb32354e49b1c950c28cfd673c323849aed86459f209eee57011631267a5d9914a706a9cb80ae2f00562146769c700b61aec8b3a5f209eee57013611194d1c4019e2915334dc92ae2ecc8a5389c9a9c09f06bd13804b014a7226b9ce24e3593cbb327019bfe00abd2bb89624b264d48e4894c2d2ee5701d5e15dc49b25430a33472b8dc05d764599b95c02dc4625cabc893227cc4d4e571b80cdd72f0075c9895e449814a5c5795b95c6e032722ea409a71274bdc046e01ad8932c29cb5c036d7802) (p 336 36 9 0x4bbe99af16b25cf82b112387a22668ac7a1f6b2a43261230ad9a228a9f24e0f0b888f8585007d9a8e 0x122d0904f78595ac97228c30984ba7b86e16b430b2c2d9396629b2ca568a925cc05f9b5c4d45186130974f70dc2d649b1b81bcc8bac6295a272827b980bf4028c30984ba7b86e16b24d8dc0b56c536594abc6a9c91684827b946184c25d3da56fb75b48e48b5926c6e06ab629b2ca568af9a88abb4b946184c25af4c05f9b5ac936372b8179aa8645a1209ef0b2c146184c25d3dc56b72a18595ea8602fcd9a54f25932d89c701b86146d56b12df24d8c3aed2ef7415088b692959cc05f42d95cae03ede225a0d51a718d9c552bc1dc352991758d542bc2cd4455da5de64a8632ca76624d8dcae05add24d8dca248f4a244fda5361a8b61c01db89b25430a36224574b10b4aadd2e4c25af6b7593017ea0e3702f6db5c8ca6b0d813ca53714abd5f591a88abb72b812b6ab015b2624d92a18cb29b95c6e02a445c98aa4e571b80793eac5d99096c35c8d1629b2ca5563513cba92a91157651ae159c31d72b8169292d0c0e466ba9ab08033d5d6c536594aad54ad1a89e5d494e48b42413dca2f42612e9ed2703d2335d4d584055d8c6729b2ca538701b6b9194d584055ccecc29b2ca5563513cba929c91684827b945e84c25d3da50b2bd5538e083ac0d2b542ce0914c0f0b2b259e64a86130974f70946a75436477153c964c891229ae527178c14a7152351157697a8930974f70c75cae046895fc01daa4a4019ca6cb7a4714d176314a706a2ea4a7245a1209eee05b0c2531d669c621469c4c25d3da536a6b80f))))
private theorem chk89:chunk atoms clauses wt 68 224 89 200:=cS (by decide +kernel)
private theorem chk289:chunk atoms clauses wt 68 224 289 83:=cS (by decide +kernel)
theorem cut {zH zP zQ zR zT zoPhi2 zY za zb zd ze zF zg zg1 zh zi zk zl zm zo zs zU zX zy zyy zzd:ℤ}
(h0:(ze>=0)) (h1:(ze<=1)) (h2:(zi>=0)) (h3:(zi<=ze)) (h4:(zb>=0)) (h6:(zH>=0)) (h7:(zH<=(ze-zi))) (h8:(za>=0)) (h9:(zh>=(-zi))) (h10:((za+zh)=((2*zo)+zy))) (h12:(zm>=0)) (h13:(zm<=(2*(zo+(2*zg))))) (h14:(((2*((zm+1)/2))-(2*zi))<=zk)) (h16:(zy>=0)) (h17:(zy<=1)) (h18:(zF>=0)) (h19:(zF<=1)) (h20:(zzd>=0)) (h21:(zo=((2*zd)+zF))) (h22:(zQ=(zd+(2*zg1)))) (h26:((-((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))+1))<=(4*zT))) (h28:(zg>=0)) (h29:(zg1>=0)) (h30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))) (h34:(((zT+zk)+(3*zi))>=0)) (h35:((4*zR)>=(((-(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))-1)+ze))) (h37:(((((zo+zg)-za)-zR)-(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)) (h38:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ))))) (h39:(zyy>=0)) (h40:((zg=0)\/(zyy=0))) (h41:((2*zX)=(((zk+(4*zH))-(2*za))-(4*zR)))) (h42:((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))) (h43:(zU=((((zo+(2*zg))+zT)-za)-(2*zR)))) (h45:(((zX>=zY)\/(zX>=0))/\((zY>=zX)\/(zY>=0))/\((zX<=0)\/(zY<=0)))) (h54:(zs=(max 0 (-zoPhi2)))) (h55:((zd+(2*zzd))>=(-zi))) (h56:(((ze+zo)+(2*zyy))>=0)) (h57:((zm>0)->((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))<=((((((2*zQ)+(2*zyy))+za)+ze)-zi)-zm)))) (h58:(zd<=zP)) (h59:((zP+zd)>=0)) (h63:((((zy-(4*zyy))>=(zF-(4*zzd)))\/((zy-(4*zyy))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))/\(((zF-(4*zzd))>=(zy-(4*zyy)))\/((zF-(4*zzd))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))/\(((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zy-(4*zyy)))\/((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zF-(4*zzd)))))) (h64:((((2*(zzd+zR))>=(2*(zg1+zT)))\/((2*(zzd+zR))>=(2*zoPhi2)))/\(((2*(zg1+zT))>=(2*(zzd+zR)))\/((2*(zg1+zT))>=(2*zoPhi2)))/\(((2*zoPhi2)>=(2*(zzd+zR)))\/((2*zoPhi2)>=(2*(zg1+zT)))))) (h65:(((((((-zl)-zo)+(2*zzd))-(2*zyy))>=((((2*zT)+zP)-zd)-(2*zyy)))\/(((((-zl)-zo)+(2*zzd))-(2*zyy))>=(2*zoPhi2)))/\((((((2*zT)+zP)-zd)-(2*zyy))>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/(((((2*zT)+zP)-zd)-(2*zyy))>=(2*zoPhi2)))/\(((2*zoPhi2)>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/((2*zoPhi2)>=((((2*zT)+zP)-zd)-(2*zyy)))))) (h66:(((((((-zl)-zo)+(2*zg1))-(2*zg))>=((((2*zR)+zP)-zd)-(2*zg)))\/(((((-zl)-zo)+(2*zg1))-(2*zg))>=(2*zoPhi2)))/\((((((2*zR)+zP)-zd)-(2*zg))>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/(((((2*zR)+zP)-zd)-(2*zg))>=(2*zoPhi2)))/\(((2*zoPhi2)>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/((2*zoPhi2)>=((((2*zR)+zP)-zd)-(2*zg)))))) (h68:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0)) (h69:(((zR-zT)%2)=0)) (h70:(((zX+zU)%2)=0)) (h74:(((zR-zT)%4)=0))
 :0<=((((((((0+(zk*2))+(zs*(-4)))+(za*1))+(zd*(-2)))+(zo*2))+(zi*8))+((za%2)*(-1)))+(zP*2)):=by
 by_contra! bad
 let zdv0:ℤ:=((((za+ze)-zi)-zm)/2)
 let zdv1:ℤ:=((zm+1)/2)
 let zmm6:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zmm7:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zmm11:ℤ:=(max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))
 let zdv12:ℤ:=(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zdv13:ℤ:=(zh/4)
 let zdv14:ℤ:=(zo/2)
 let zdv15:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zmm16:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zmm17:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zmm18:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zdv23:ℤ:=(za/2)
 let zdv24:ℤ:=((zR-zT)/2)
 let zdv25:ℤ:=((zX+zU)/2)
 let zdv29:ℤ:=((zR-zT)/4)
 refine close atoms clauses wt 289 68 224 82 chk289 rfl (b 21 (b 10 (b 5 (b 2 (b 1 (l zH) (l zP)) (b 3 (l zQ) (b 4 (l zR) (l zT)))) (b 7 (b 6 (l zoPhi2) (l zY)) (b 8 (l za) (b 9 (l zb) (l zd))))) (b 15 (b 12 (b 11 (l zdv0) (l zdv1)) (b 13 (l zdv12) (b 14 (l zdv13) (l zdv14)))) (b 18 (b 16 (l zdv15) (b 17 (l zdv23) (l zdv24))) (b 19 (l zdv25) (b 20 (l zdv29) (l ze)))))) (b 31 (b 26 (b 23 (b 22 (l zF) (l zg)) (b 24 (l zg1) (b 25 (l zh) (l zi)))) (b 28 (b 27 (l zk) (l zl)) (b 29 (l zm) (b 30 (l zmm11) (l zmm16))))) (b 36 (b 33 (b 32 (l zmm17) (l zmm18)) (b 34 (l zmm6) (b 35 (l zmm7) (l zo)))) (b 39 (b 37 (l zs) (b 38 (l zU) (l zX))) (b 40 (l zy) (b 41 (l zyy) (l zzd))))))) (Trace75.append chk89 ?_)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/(-1)*zg1<0\/(-1)+(zF)<0\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)+(zF)\/0<=(-1)*zg1\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/(-1)*zg<0\/(-1)+(zy)<0\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)+(zy)\/0<=(-1)*ze\/0<=(-1)*zg\/False
  clear*-h30
  first | omega | grind only
 ·change 0<=(-1)*zP+((-2)*zR+(2*zoPhi2+(zd+(2*zg))))\/0<=2*zoPhi2+(2*zg+((-2)*zg1+(zl+(zo))))\/False
  clear*-h66
  first | omega | grind only
 ·change 0<=(-1)*zP+((-2)*zR+(zd+(2*zg1+((-1)*zl+((-1)*zo)))))\/0<=(-2)*zoPhi2+((-2)*zg+(2*zg1+((-1)*zl+((-1)*zo))))\/False
  clear*-h66
  first | omega | grind only
 ·change 0<=zP+(2*zT+((-2)*zoPhi2+((-1)*zd+((-2)*zyy))))\/0<=zP+(2*zT+((-1)*zd+(zl+(zo+((-2)*zzd)))))\/False
  clear*-h65
  first | omega | grind only
 ·change 0<=(-1)*zR+(zoPhi2+((-1)*zzd))\/0<=(-1)*zT+(zoPhi2+((-1)*zg1))\/False
  clear*-h64
  first | omega | grind only
 ·change 0<=(-2)*zP+(2*zd+(zF+(4*zyy)))\/0<=zF+((-1)*zy+(4*zyy+((-4)*zzd)))\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-1)*zm\/0<=2*zQ+(za+(ze+((-1)*zi+((-1)*zm+((-1)*zmm18+(2*zyy))))))\/False
  clear*-h57
  first | omega | grind only
 ·change 0<=(-1)*ze+(zmm18+((-1)*zo+((-2)*zyy)))\/0<=(-1)*zmm17+(zmm18)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zdv1+((-2)*ze+(zi+(zmm16)))\/0<=(-1)*zdv15+(zmm16)\/False
  clear * -
  first | omega | grind only
 ·change (-1)*zoPhi2<0\/0<=(-1)*zoPhi2+((-1)*zs)\/False
  clear*-h54
  first | omega | grind only
 ·change 0<=(-1)*zs\/0<=(-1)*zoPhi2\/False
  clear*-h54
  first | omega | grind only
 ·change 0<=(-1)*zY\/0<=(-1)*zX\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=zY\/0<=zY+((-1)*zX)\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=(-1)*zg\/0<=(-1)*zyy\/False
  clear*-h40
  first | omega | grind only
 ·change 0<=(-1)*zg\/0<=2*zQ+(za+(ze+((-1)*zi+((-1)*zm))))\/False
  clear*-h38
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zdv1+((-1)*ze+(2*zg+(zi+((-1)*zmm11+(zo))))))\/0<=(-1)*zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(3*zi+((-1)*zmm7))\/0<=zmm6+((-1)*zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-1)*zh+(2*zi+(2*zm+((-1)*zmm6))))\/0<=(-1)*ze+(4*zi+(4*zm+((-1)*zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)+((-1)*zP+(zd+((-1)*zdv23+((-4)*zi+((-1)*zk+((-1)*zo+(2*zs)))))))\/False
  clear*-bad
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(4*zdv29))\/False
  clear*-h74
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-4)*zdv29))\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv25+((-1)*zU+((-1)*zX))\/False
  clear*-h70
  first | omega | grind only
 ·change 0<=(-2)*zdv25+(zU+(zX))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(2*zdv24))\/False
  clear*-h69
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-2)*zdv24))\/False
  clear * -
  first | omega | grind only
 ·change 0<=3*zP+((-6)*zb+(11*zd+(2*zdv23+(28*zi+(6*zk+((-4)*zl+((-4)*zo+((-2)*zs))))))))\/False
  clear*-h68
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv23))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zP+(zd)\/False
  clear*-h59
  first | omega | grind only
 ·change 0<=zP+((-1)*zd)\/False
  clear*-h58
  first | omega | grind only
 ·change 0<=ze+((-1)*zmm18+(zo+(2*zyy)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm17\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*za+((-1)*zmm16+(zmm17)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv1+(2*ze+((-1)*zi+((-1)*zmm16)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(2*zdv15+((-3)*ze+(3*zi)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(za+((-2)*zdv15+(3*ze+((-3)*zi))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+(zo+(2*zyy))\/False
  clear*-h56
  first | omega | grind only
 ·change 0<=zd+(zi+(2*zzd))\/False
  clear*-h55
  first | omega | grind only
 ·change 0<=1+(2*zdv14+((-1)*zo))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv14+(zo)\/False
  clear * -
  first | omega | grind only
 ·change 0<=3+(4*zdv13+((-1)*zh))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-4)*zdv13+(zh)\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zR+((-1)*zT+(za+((-2)*zg+((-1)*zo+(zU)))))\/False
  clear*-h43
  first | omega | grind only
 ·change 0<=(-2)*zR+(zT+((-1)*za+(2*zg+(zo+((-1)*zU)))))\/False
  clear*-h43
  first | omega | grind only
 ·change 0<=4*zR+(2*zY+(2*za+((-2)*zg+(zl+((-1)*zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zR+((-2)*zY+((-2)*za+(2*zg+((-1)*zl+(zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zH+(4*zR+(2*za+((-1)*zk+(2*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=4*zH+((-4)*zR+((-2)*za+(zk+((-2)*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=zyy\/False
  clear*-h39
  first | omega | grind only
 ·change 0<=zQ+(zR+(za+(zdv12+((-1)*zg+((-1)*zo)))))\/False
  clear*-h37
  first | omega | grind only
 ·change 0<=1+((-2)*zdv12+(zmm11))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(4*zR+((-1)*ze+(zmm7)))\/False
  clear*-h35
  first | omega | grind only
 ·change 0<=zT+(3*zi+(zk))\/False
  clear*-h34
  first | omega | grind only
 ·change 0<=zg1\/False
  clear*-h29
  first | omega | grind only
 ·change 0<=zg\/False
  clear*-h28
  first | omega | grind only
 ·change 0<=1+(4*zT+(zmm7))\/False
  clear*-h26
  first | omega | grind only
 ·change 0<=(-1)*zmm6+(zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+((-3)*zi+(zmm7))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(zh+((-2)*zi+((-2)*zm+(zmm6))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+((-4)*zi+((-4)*zm+(zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zQ+((-1)*zd+((-2)*zg1))\/False
  clear*-h22
  first | omega | grind only
 ·change 0<=(-1)*zQ+(zd+(2*zg1))\/False
  clear*-h22
  first | omega | grind only
 ·change 0<=(-2)*zd+((-1)*zF+(zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=2*zd+(zF+((-1)*zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=zzd\/False
  clear*-h20
  first | omega | grind only
 ·change 0<=1+((-1)*zF)\/False
  clear*-h19
  first | omega | grind only
 ·change 0<=zF\/False
  clear*-h18
  first | omega | grind only
 ·change 0<=1+((-1)*zy)\/False
  clear*-h17
  first | omega | grind only
 ·change 0<=zy\/False
  clear*-h16
  first | omega | grind only
 ·change 0<=(-2)*zdv1+(2*zi+(zk))\/False
  clear*-h14
  first | omega | grind only
 ·change 0<=2*zdv1+((-1)*zm)\/False
  clear * -
  first | omega | grind only
 ·change 0<=4*zg+((-1)*zm+(2*zo))\/False
  clear*-h13
  first | omega | grind only
 ·change 0<=zm\/False
  clear*-h12
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv0+((-1)*ze+(zi+(zm)))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-2)*zdv0+(ze+((-1)*zi+((-1)*zm))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zh+((-2)*zo+((-1)*zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zh+(2*zo+(zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=zh+(zi)\/False
  clear*-h9
  first | omega | grind only
 ·change 0<=za\/False
  clear*-h8
  first | omega | grind only
 ·change 0<=(-1)*zH+(ze+((-1)*zi))\/False
  clear*-h7
  first | omega | grind only
 ·change 0<=zH\/False
  clear*-h6
  first | omega | grind only
 ·change 0<=zb\/False
  clear*-h4
  first | omega | grind only
 ·change 0<=ze+((-1)*zi)\/False
  clear*-h3
  first | omega | grind only
 ·change 0<=zi\/False
  clear*-h2
  first | omega | grind only
 ·change 0<=1+((-1)*ze)\/False
  clear*-h1
  first | omega | grind only
 ·change 0<=ze\/False
  clear*-h0
  first | omega | grind only
end Bill80xuDgTTa0
namespace Bill80xuDgTTb0
private def atoms:At:=(b 94 (b 47 (b 23 (b 11 (b 5 (b 2 (b 1 (l (v 24)) (l (C 1 (M0 (-1) 24)))) (b 3 (l (v 29)) (b 4 (l (V 24 (M0 (-1) 29))) (l (v 8))))) (b 8 (b 6 (l (v 0)) (b 7 (l (M (-1) 0 (V 24 (M0 (-1) 29)))) (l (v 7)))) (b 9 (l (V 28 (v 29))) (b 10 (l (M (-1) 7 (M (-1) 28 (M 2 40 (v 43))))) (l (V 7 (V 28 (M (-2) 40 (M0 (-1) 43))))))))) (b 17 (b 14 (b 12 (l (V 7 (M (-2) 10 (V 24 (M (-1) 29 (M0 (-1) 32)))))) (b 13 (l (C 1 (M (-1) 7 (M 2 10 (M (-1) 24 (V 29 (v 32))))))) (l (v 32)))) (b 15 (l (M 4 26 (M (-1) 32 (M0 2 40)))) (b 16 (l (M 2 11 (M0 (-1) 32))) (l (M (-2) 11 (M 2 29 (v 30))))))) (b 20 (b 18 (l (v 43)) (b 19 (l (C 1 (M0 (-1) 43))) (l (v 25)))) (b 21 (l (C 1 (M0 (-1) 25))) (b 22 (l (v 45)) (l (M 2 9 (V 25 (M0 (-1) 40))))))))) (b 35 (b 29 (b 26 (b 24 (l (M (-2) 9 (M (-1) 25 (v 40)))) (b 25 (l (M (-1) 2 (V 9 (M0 2 27)))) (l (V 24 (M (-4) 29 (M (-4) 32 (v 38))))))) (b 27 (l (M (-1) 7 (V 28 (M (-2) 29 (M (-2) 32 (v 38)))))) (b 28 (l (M (-1) 7 (M (-3) 29 (v 39)))) (l (M (-1) 38 (v 39)))))) (b 32 (b 30 (l (C 1 (M 4 4 (v 39)))) (b 31 (l (v 26)) (l (v 27)))) (b 33 (l (C 1 (M 2 12 (M0 (-1) 31)))) (b 34 (l (M 2 12 (V 25 (M0 (-1) 31)))) (l (M (-2) 12 (M (-1) 25 (v 31)))))))) (b 41 (b 38 (b 36 (l (V 4 (M 3 29 (v 30)))) (b 37 (l (C 1 (M 4 3 (M (-1) 24 (v 39))))) (l (V 7 (V 11 (V 24 (M (-2) 26 (M (-1) 29 (V 33 (M0 (-1) 40)))))))))) (b 39 (l (v 33)) (b 40 (l (C 1 (M (-2) 13 (v 33)))) (l (V 2 (V 3 (V 7 (V 13 (M (-1) 26 (M0 (-1) 40)))))))))) (b 44 (b 42 (l (v 44)) (b 43 (l (M 4 0 (M (-4) 3 (M (-2) 7 (V 30 (M0 (-2) 42)))))) (l (M (-4) 0 (M 4 3 (M 2 7 (M (-1) 30 (M0 2 42)))))))) (b 45 (l (M (-4) 3 (M (-2) 6 (M (-2) 7 (M 2 26 (M (-1) 31 (v 40))))))) (b 46 (l (M 4 3 (M 2 6 (M 2 7 (M (-2) 26 (V 31 (M0 (-1) 40))))))) (l (M (-4) 14 (v 28))))))))) (b 70 (b 58 (b 52 (b 49 (b 48 (l (C 3 (M 4 14 (M0 (-1) 28)))) (l (M (-2) 15 (v 40)))) (b 50 (l (C 1 (M 2 15 (M0 (-1) 40)))) (b 51 (l (V 9 (V 29 (M0 2 45)))) (l (C 1 (V 7 (M (-2) 16 (M 3 24 (M0 (-3) 29))))))))) (b 55 (b 53 (l (M (-1) 7 (M 2 16 (M (-3) 24 (M0 3 29))))) (b 54 (l (C 1 (M (-1) 7 (M (-1) 34 (v 35))))) (l (V 1 (M0 (-1) 9))))) (b 56 (l (V 1 (v 9))) (b 57 (l (V 1 (V 9 (M0 (-2) 17)))) (l (M (-1) 1 (M (-1) 9 (M0 2 17)))))))) (b 64 (b 61 (b 59 (l (V 11 (M (-2) 26 (V 28 (V 29 (V 37 (M0 (-1) 40))))))) (b 60 (l (v 37)) (l (C 1 (M (-2) 18 (v 37)))))) (b 62 (l (M 2 18 (M0 (-1) 37))) (b 63 (l (V 1 (V 3 (V 18 (M (-1) 26 (v 29)))))) (l (V 7 (M0 (-2) 19)))))) (b 67 (b 65 (l (C 1 (M (-1) 7 (M0 2 19)))) (b 66 (l (M 3 1 (M (-6) 8 (M 11 9 (M 2 19 (M 28 29 (M 6 30 (M (-4) 31 (M (-4) 40 (M0 (-2) 41)))))))))) (l (V 3 (M (-1) 4 (M0 (-2) 20)))))) (b 68 (l (M (-1) 3 (V 4 (M0 2 20)))) (b 69 (l (M (-2) 21 (v 42))) (l (C 1 (M 2 21 (M0 (-1) 42))))))))) (b 82 (b 76 (b 73 (b 71 (l (V 3 (M (-1) 4 (M0 (-4) 22)))) (b 72 (l (M (-1) 3 (V 4 (M0 4 22)))) (l (V 3 (M (-1) 4 (M0 (-8) 23)))))) (b 74 (l (C 7 (M (-1) 3 (V 4 (M0 8 23))))) (b 75 (l (C (-1) (M (-1) 1 (M (-1) 9 (M (-2) 19 (M (-4) 29 (M (-1) 30 (M0 2 41)))))))) (l (V 7 (M (-1) 28 (M 2 29 (M 2 32 (M0 (-1) 38))))))))) (b 79 (b 77 (l (M (-1) 24 (M 4 29 (M 4 32 (M0 (-1) 38))))) (b 78 (l (V 7 (M 3 29 (M0 (-1) 39)))) (l (V 38 (M0 (-1) 39))))) (b 80 (l (M (-1) 7 (M (-1) 11 (M (-1) 24 (M 2 26 (V 29 (M (-1) 33 (v 40)))))))) (b 81 (l (M0 (-1) 33)) (l (M0 (-1) 26)))))) (b 88 (b 85 (b 83 (l (M 2 2 (V 7 (V 24 (M (-1) 29 (M0 (-1) 32)))))) (b 84 (l (M0 (-1) 44)) (l (v 6)))) (b 86 (l (V 6 (M0 (-1) 42))) (b 87 (l (M0 (-1) 6)) (l (M0 (-1) 42))))) (b 91 (b 89 (l (M0 (-1) 27)) (b 90 (l (M0 (-1) 45)) (l (M (-1) 24 (M 4 26 (M0 (-4) 44)))))) (b 92 (l (M 4 26 (M0 (-1) 43))) (b 93 (l (M0 (-1) 41)) (l (M0 (-1) 5))))))))) (b 141 (b 117 (b 105 (b 99 (b 96 (b 95 (l (M (-1) 5 (M0 (-1) 41))) (l (M (-1) 11 (M (-2) 24 (V 29 (v 34)))))) (b 97 (l (M (-1) 16 (v 34))) (b 98 (l (M (-1) 24 (V 36 (M (-1) 40 (M0 (-2) 44))))) (l (M (-1) 35 (v 36)))))) (b 102 (b 100 (l (M0 (-1) 32)) (b 101 (l (M 2 2 (V 7 (V 24 (M (-1) 29 (M (-1) 32 (M (-1) 36 (M0 2 44)))))))) (l (M (-1) 11 (M 2 26 (M (-1) 28 (M (-1) 29 (M (-1) 37 (v 40))))))))) (b 103 (l (M0 (-1) 37)) (b 104 (l (M (-2) 1 (M 2 9 (V 25 (M0 4 44))))) (l (V 25 (M (-1) 43 (M 4 44 (M0 (-4) 45))))))))) (b 111 (b 108 (b 106 (l (M (-1) 3 (V 5 (M0 (-1) 45)))) (b 107 (l (M (-1) 4 (V 5 (M0 (-1) 27)))) (l (M (-1) 1 (M (-2) 3 (M 2 5 (V 9 (M0 2 26)))))))) (b 109 (l (M 2 5 (M 2 26 (M (-2) 27 (V 31 (v 40)))))) (b 110 (l (V 1 (M (-1) 9 (M (-2) 26 (M0 (-2) 45))))) (l (V 1 (M (-1) 9 (M (-2) 27 (M0 (-2) 44)))))))) (b 114 (b 112 (l (C (-1) (v 43))) (b 113 (l (M0 (-1) 24)) (l (C (-1) (v 25))))) (b 115 (l (v 19)) (b 116 (l (M 3 4 (V 24 (M (-1) 29 (M (-1) 32 (v 39)))))) (l (C 1 (M 4 4 (V 22 (M (-1) 24 (v 39))))))))))) (b 129 (b 123 (b 120 (b 118 (l (M0 (-1) 9)) (b 119 (l (C 1 (v 3))) (l (C (-1) (v 18))))) (b 121 (l (C (-2) (v 17))) (b 122 (l (M0 (-1) 7)) (l (M (-1) 13 (v 33)))))) (b 126 (b 124 (l (C (-1) (V 7 (M (-1) 9 (M (-1) 19 (v 26)))))) (b 125 (l (V 19 (V 28 (M0 (-1) 40)))) (l (M (-1) 18 (v 37))))) (b 127 (l (C 3 (v 3))) (b 128 (l (C (-1) (M0 (-1) 4))) (l (C (-1) (V 1 (M (-1) 8 (M 2 9 (M 7 29 (M 2 30 (M (-1) 31 (M0 (-1) 40))))))))))))) (b 135 (b 132 (b 130 (l (C (-1) (M (-1) 9 (M (-1) 29 (v 41))))) (b 131 (l (C 2 (M0 (-1) 30))) (l (v 3)))) (b 133 (l (C (-1) (M (-1) 3 (V 4 (M0 3 22))))) (b 134 (l (M 2 1 (M (-4) 8 (M 7 9 (M 18 29 (M 3 30 (M (-3) 31 (M0 (-3) 40)))))))) (l (V 1 (M 2 3 (V 5 (V 6 (V 7 (M (-1) 8 (V 9 (M (-1) 19 (M (-1) 27 (M 4 29 (M (-1) 40 (v 41)))))))))))))))) (b 138 (b 136 (l (C (-5) (v 40))) (b 137 (l (C (-1) (v 17))) (l (C (-1) (M (-2) 0 (M 2 3 (V 7 (M (-3) 8 (M 6 9 (M 12 29 (M 2 30 (M (-2) 31 (M (-2) 40 (v 42)))))))))))))) (b 139 (l (C (-1) (M (-2) 0 (M (-1) 1 (M 2 3 (V 7 (M (-2) 29 (M (-1) 30 (V 41 (v 42)))))))))) (b 140 (l (C (-1) (M (-1) 11 (M 2 29 (v 30))))) (l (C (-1) (v 22))))))))) (b 165 (b 153 (b 147 (b 144 (b 142 (l (C 6 (M0 (-1) 30))) (b 143 (l (C (-3) (M (-1) 0 (V 3 (V 7 (M (-1) 21 (v 42))))))) (l (C (-2) (v 9))))) (b 145 (l (C (-1) (M 2 0 (V 1 (M (-2) 3 (M (-1) 7 (M (-3) 8 (M 5 9 (M 12 29 (M 3 30 (M (-2) 31 (M (-2) 40 (M0 (-1) 42))))))))))))) (b 146 (l (C (-4) (M 2 0 (M (-2) 3 (M (-1) 7 (V 30 (M0 (-1) 42))))))) (l (C (-1) (v 16)))))) (b 150 (b 148 (l (M (-1) 7 (V 16 (V 19 (M (-2) 24 (M0 2 29)))))) (b 149 (l (C (-1) (V 1 (V 3 (M (-1) 5 (M (-1) 9 (M0 (-1) 26))))))) (l (M0 (-1) 10)))) (b 151 (l (C (-1) (v 19))) (b 152 (l (C 5 (M (-1) 3 (V 4 (V 22 (M0 7 23)))))) (l (M (-2) 0 (V 3 (V 5 (V 9 (V 18 (V 19 (V 26 (M (-1) 27 (V 29 (M (-1) 37 (v 42)))))))))))))))) (b 159 (b 156 (b 154 (l (C (-1) (v 23))) (b 155 (l (C 1 (M (-1) 20 (V 22 (M0 2 23))))) (l (C (-1) (M 2 0 (V 1 (M (-4) 3 (M (-2) 6 (M (-2) 7 (M (-1) 9 (M 3 29 (V 30 (M (-1) 31 (V 40 (M0 (-1) 42))))))))))))))) (b 157 (l (C 2 (M (-1) 9 (M (-1) 19 (M (-2) 29 (M (-1) 30 (v 41))))))) (b 158 (l (C (-1) (V 11 (M (-4) 23 (V 24 (M (-4) 29 (M (-4) 32 (v 38)))))))) (l (C 1 (M (-1) 22 (M0 3 23))))))) (b 162 (b 160 (l (C (-2) (M (-3) 0 (M 3 3 (M 2 7 (M (-1) 21 (M (-3) 22 (V 24 (M 2 29 (M0 2 42)))))))))) (b 161 (l (V 7 (M (-1) 9 (V 14 (M0 (-1) 25))))) (l (C 1 (V 7 (M 2 14 (M (-1) 25 (M0 (-1) 40)))))))) (b 163 (l (M (-1) 7 (M (-1) 9 (V 10 (M (-1) 13 (M (-1) 24 (V 26 (V 29 (V 32 (v 40)))))))))) (b 164 (l (M (-1) 16 (M 2 24 (M0 (-2) 29)))) (l (C (-4) (v 9)))))))) (b 177 (b 171 (b 168 (b 166 (l (C (-1) (V 7 (V 9 (M (-1) 14 (V 28 (M0 (-2) 40))))))) (b 167 (l (C (-1) (V 7 (V 11 (M (-2) 26 (V 27 (V 33 (M0 (-1) 40)))))))) (l (C (-1) (V 1 (M (-1) 8 (M 2 9 (M 8 29 (M 2 30 (M (-1) 31 (M0 (-1) 40))))))))))) (b 169 (l (C (-2) (M (-1) 0 (M (-1) 19 (M (-1) 21 (V 26 (M (-3) 29 (M (-1) 30 (V 41 (v 42)))))))))) (b 170 (l (M (-1) 7 (V 16 (V 19 (M (-1) 24 (v 29)))))) (l (v 40))))) (b 174 (b 172 (l (C (-1) (M (-1) 9 (M (-1) 11 (M (-1) 19 (M (-1) 29 (v 41))))))) (b 173 (l (V 2 (V 11 (V 19 (V 24 (M (-1) 29 (M0 (-1) 32))))))) (l (V 3 (M (-3) 29 (M (-3) 32 (v 38))))))) (b 175 (l (C (-1) (M (-1) 1 (V 4 (M (-1) 9 (V 11 (V 17 (M (-1) 19 (M (-1) 38 (V 39 (v 41))))))))))) (b 176 (l (C (-1) (V 2 (V 4 (V 7 (M (-1) 17 (M (-2) 19 (V 24 (M (-1) 29 (v 41)))))))))) (l (C (-1) (M (-1) 11 (M (-1) 17 (M (-1) 19 (M (-1) 29 (v 41))))))))))) (b 183 (b 180 (b 178 (l (C (-1) (M (-1) 2 (M (-1) 4 (M (-1) 9 (M (-1) 11 (M (-1) 15 (M (-1) 19 (M (-1) 29 (v 40)))))))))) (b 179 (l (C (-1) (M (-1) 9 (M (-1) 15 (v 40))))) (l (C (-2) (V 7 (M (-1) 10 (v 16))))))) (b 181 (l (C (-1) (V 7 (M (-1) 16 (M 2 24 (M0 (-1) 29)))))) (b 182 (l (M (-1) 16 (V 19 (M 2 24 (M0 (-1) 29))))) (l (C (-1) (M (-1) 26 (V 27 (V 44 (M0 (-1) 45))))))))) (b 186 (b 184 (l (C (-1) (M (-1) 11 (M (-1) 19 (M (-1) 29 (v 41)))))) (b 185 (l (C (-1) (V 11 (V 24 (V 28 (M (-2) 29 (M (-4) 32 (v 38)))))))) (l (C (-2) (V 5 (M (-1) 8 (M 2 9 (M (-1) 12 (M (-1) 19 (M (-1) 27 (M 4 29 (V 30 (M (-1) 40 (v 41)))))))))))))) (b 187 (l (V 3 (M 3 4 (M (-2) 22 (M (-1) 24 (v 38)))))) (b 188 (l (C (-1) (M 2 3 (M 2 4 (M (-5) 22 (M (-1) 24 (v 38))))))) (l (v 15))))))))))
private def clauses :DB:=let p:=packedRow (readClause 10 5);(b 242 (b 121 (b 60 (b 30 (p 0 30 4 0xddddddddddddddccccccccbbbbaa97 0x3d03e01ec0f407903c01dc0ec07503a01cc0e407103801f81f01e81e01d81d01c81c01f03c0740e01e0701c0c1) (p 30 30 4 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeedd 0x3d81f407c81f007b81ec07a81e807981e407881e007781dc07681d807581d407481d007381cc07281c807181c407081c007f03f01)) (b 90 (p 60 30 5 0x2f7bdef7bdef7bdef7bbdef7bdef7bdef739ce 0x399941723182e26105c0be0b797616eae02db5a05b2b00b5d5816aaa02d35105a4a20b413c1672682cc4b059407240e401c7038c07140e201c3038407040e001fe07f01fa07e01) (p 90 31 8 0xa9614f3d6aa94f616fa7a71f3f8f5f1f1f574f2f473f1f2727272717171717 0x30d81c05d49540b65a66d5eab4b63f1e8bc562704a58642e0a956c9b4b64521824ac2a0a95419b48a430491843f91e4521c186c11d4fe4aa05aa6d5e8fc0af22f04773a92a8340b4cfabd5696c7a2f1589c1205792581255026d1087c36f223004aa0cda210f86c12077095fceafe9581d5bd473f3dd605f237f9dd2b0703b3a6fb7b5eae7e56423e36120fc216a7f3bbaa560e07674df6f6b56cfcf4bcac9c241f854fd3cbb87f88123151107e11fd52b03aefaf3977a5e4e46423e362a0b468fd9ff2cbc9c8c7c6c573014bf7bce687f44f4d0fdd2b03aefb7a423e37e457c3bbb3a9f5ccf41f849f447a49d818be5956fb9211f1b0523cc7672661a160a3f92043c3f1d8f00189b0e2e00313bf47c006268b83780c4ee6d05d8d60ba9a41743382))) (b 181 (b 151 (p 121 30 8 0x2b4622bb342b3d46bb467ca93db2a9857c4758576a2f8f4f7c9773c7bba0 0xcba32934789964a9021b0bb840a3e506d6b077525502d96a9b57aab2c95c8e3f1681dc20b54419c4a35326409a5c20517243481de426451a771ecee551b2077255067b3b9547c7a371978a551a816c9c57aa92c91c7e2d03b85e4e251a98e469125700b85e43e30ee752551e816a9f57a471f8f5e46e2efd7725506816cb4cfabd1f8ac3e1b0481dc2f24b167f91c4207708d8ac4dd6ff6c9b57aa92c9560e471f8b44a095b3c9c49e2b1375b64dabd55964aa3f1689412077082d6ce24b1475a5502cf37ad4ae2503ad80af2711d893ad2a83679bd6a571281d6c05711bebd165b52b07b6e2231175b3ce2b5128056ce227d76e5a26220fc3e5c5465620ee3e9cc5a1d0d81dc3067117fed5bd3fb817ddd72b0703b3a6fb7a7e56120fc3ade5468faf2cb47c6c47338a8c9c3dfc9540b54dabd238fc5a0579388dc3dfa9540b4d7a3d168ac421f0db580af271217bba9fc9540b557a471fb580b0633efd52b0703b3a6faf3977a7e5e564e463e362a120fc3ad46c6030e4aa05b26d5eabcb2571f8bc4e0903b8416ac8328d4c2602ea4aa3502d55eab4b63f1e8bc4e096b0151) (p 151 30 9 0x1d04f471188ccd8196056cd478d0e6972bb7d2ee85d9fcb0c415aa50b036fb7c6885 0xc95ce9540b65aa6d33af552592893d3e474ea64622d1487c02a07928d9d109e9f1787c361971919ecd63f32772550e816a9f57a471ebc9607e85412f8b452230a8fa017c5e2911855e43d2a816cb54dabd54964a24f4f91c622f0f86c0e018338d62a35b3f92c863d197725516816c9f4cebd54964aa5127a7c622d1487c360970bc946e67c8d4495c8e0700bca0c4e792f8ca344bd5d49540b65aa6d5eaacb25728a848e3f1881dc20b5441946b7aa56076755b6f6ad655d1cfcb42fcb8a8d1b4d7b0715ae05cc5dc953b9b57a55838fc0af2519998c65dc95469dcdabd5791c7e077082e0ca343973e463e362a0399414657dfaa560e076755f5e72ef6a565453e851cfcc4bc9c8c7c6c54268dbcee6691669d53e3b4ea5c461503b85410651a192b9d2a816cb54da675eaa4b25127a7c8e9d4c8c45a1f00a81e4e251b399a5522816cb54dabd549648e3f1da6c5a0770c19c4a353dd2b03b3aafb7b52b2a29f428e63e47e74e748a74661f03b860c4e733798c96431f77254ee675eab4b6551f8bc4e0970bc946ae711b4a9b44c7a32ee76a551a816c9f57aa92c91c7e2d7938946966d21771f4daad2c9545e2704815e4a33b3192c8e431e8ebb92a8b40b64fa7733af552592893d3e311687c36097938946e64b2390c79dc9540b64fa675eaa4b2572893d42311789c12e17928d8cd647218fc7664ee4aa35168740b54fabd5696cae3f1e8bc4e0902b19a4be648f428b98205b2d53db3552592b91c5a0770b88e)) (b 211 (p 181 30 8 0x87cd58e88e6acdcd7c738573e8c446a9a92bc4972b8e616acdbbe8c4bb8e 0xf572caeceab6ded5acaba39f969485d1a1a7bb9ca956cb4cfabd2893d3e31178ac4e1f0d8240ee179a8d6d392a83368843e1b048149d36431e773952ad93eaf552592b9449e9f188b4521f0d8240ee107a8d9d363f1773b952ad536af53e9b0f86c0ef33f1f24a752e2f1388c2b0679a60bc85cee54ab65aa6d5eaa4b2572893d3e474ea64621f0481d46b642e54ab64dabd54964ae5127a8496311789c420903b85e6a35b4c2893c96311789c3e1b708160cf337494ea5c5e2711855c20579a6930666b1f993952a8d43b54dabd8391c7e053b497fb952a816a9b57a471f8ed366692e772a55b2d536af552592893d3f0723a753231168a43e010283d46ce92e54ab64dabd54964a24f5092e0e3d188bc4e2170815e6ae942d14854ba0f6f8fa44cdca9548b64dabd549660e471f8b4520507a8d2c7a32e54aa35b26d5eaa4b307238fc5a290283d46968c6703bcc4c952a8340b65aa6d33af556592b91c7e2d14825c20b7928d5a5502d96a9b57aa92cc1c8e3f168a40af251a18c3fd1f07132d75a55ae7d3cb2d7a2d148843e1b08a8cfcad96230f8642a1100b3146564aeb33a7c5a290f86d40f2519792bd5d69541a05b26d33af5525928a84622f04b85e50671a8d6bad2a8340b64dabd5596cae3f178240ee105aa20ce351a9a2ca64b214aa05b2d333af4ae5127a7c622f158843e1704b85e4e351b394c861ef54aa05b2d35e95ca2a1258f4622f1588412e171ab7525502d96a9b57aab2c95c8e3f168a40ee105aa20ca3531f99a5522816a9b57a471da6c0ee1832c0f) (p 211 31 8 0x7c2b4fbb9787586aa7d69f2bbba7afbbfa97cd8585df9f736a4fa9732219bb 0xd5dce816aaf54a9d4c8c43ee102ac4dd592a6d1089aa494ce2509845e403234981bfdd28d6caf552594ea5c5e230a815e6e35828d30a5ca956cb54dabd549660e471f8b40a0f7128d0f2caeceab7b6ded5acaba3969485d851a1813952ad5379b57a471f939620596230f86c2a1166015465e560e07674dbef6ad5e84bcac84242ea27b8ec00d4d15ca9541a05b2d336af4a24f4f8c45e2b1087c2e0903b8d46035febd52b0703b3a6db7aa34296625e564213c6069ea4813481c4a5502d96a9bcdabd55964ae47168a40e0b5441960a301a9ebe59583d96dbda959514f9f311f1b0907b0a30353ebd7cb2b0703b2db7b52b2a342625e120fc7614606aea329753a5ca9546a2d02d55eaa4aa474d8355506583814d4652ea74a551a8b40b559a755e9553e474ea5c5e230f855410671ac1c0986f50753952a896c9b57aa92c95d3e4b168a5608642f572a55b2d536af552592b9454247188bc120779b8d46035b0375b65aabd55964ae471f8b416e2519d81b4d7a5127a7c622b0f86d40b151b80eca6069541a05b2d35e9449ea1188bc56270e86c26110481d62de01b19581d9d56dbda959514f9f47311f1bf2b1a3e04e5127a7c622f1387c3607833cd6264a24f508c45e270e86e0cf35897eee595d77dbd211f1b272175b952ad936af556592b8fc5a290481dc20b51a58cbb9ca9546b5cfa6f36af48ea3332d3fbcc3c7dd61642ea72a55a6bd5596cae3d178ac4e0903b8416a8833cd4)))) (b 363 (b 302 (b 272 (p 242 30 8 0x736a2b22cd3473a0343d97772f4f8e8ec434972b6a2f2b61a04f348fd634 0x36f7fb9d02d55e8fd3a970f845c266b759abbada6655ea6462055897b0db8e66f136c6db703d86bb2172b6db2d532af556592ba745a2b148240ee105ac144b6d48133815c02ec6ea40b2586631da75321f02b80cd86bb5340b75aac9629ad82bd1da753231793811da0ce05793805d9a4a690d85de436c3037fb95aa7337af54a3b4d8c43e1b7980d0ffe7b7d39dcecb97938af9ef81cc1ddbcf25d0a217ffcf3b2e220fc3e7304ebf5daa395b6d5659957a9d1884598f3019fb0d75cadd6aaf4a6a51da75323102bcc067ec35d90b952adb6cb54e2bd54964ae5127a7d3a31158240eaec095399c4422ec35dacbe5cedb6ab2ccabd4ea6462e1660150d905e617189b1585bad539af4a6311789cc25f469caf8b7c5d812a711089af39d2a7f38a948e9d4c81cad75eaee72a55b2d53e9c57aa92c945429d188851d71ce953991c72990f91ad1253a33018bf9ece595d37d79cb65bd499d99211f07e14753a3c85ca956cb4d7a572893d3e31178ac4e210f86c120770b597d6102a50f81c5) (p 272 30 9 0x218fa6f888f8c41e919bee8353c4f8cd4740c4e7c4b9f0f8cd309f09e7c309f0f88e 0xdcdf6ea4aa05b6d96a9f596655eaa4b2a7218ed3a99178ac3e1504db598e36fb81dddecb61acd56df4ba1de51e816db5daa7d3cb2ce6655ea64622d0fb3160e06f73b0d65d69540b6db2d539af54a411da753231168ac521d04bc806c6ab783187b0d6ddce5699f4e6655ea643e07511bb0d6edf53a3b95a67d3cb2ce6655ea64561f0a8440edf702bbb5d6b68d4cb806dd2b6e946a7532e01f73b0d75ca956db65aabd55964aea720a745a2b148240f6d05a8806c6e75572a55b6d96ab2ccabd5390c769d4c8bc561f0a826dacc79b7dc0cee561aea0db6d96a9153a2d1597b0d76ab53a3ba5ca8d6db5daa7d3cb2ccabd53a75321f0adb598f36fb81ad86b6ed72b6da67332af5321f03a88dd86b72590bb9d8e54aa05b2d33e9cccebd2ba64561f04b8560b6c35b76b95bad3399957ab329a643e07581fb0d6e8f2790bd5dce54ab65a67d399957a5728a8532311789c3a0970a7960a273bb9e536026c35973b75aa735e94d3a9918b840a6edf0340b4d9e6f5e925362b1287c36d0833810c0daabd1f8ed363516894361371270ddbdfe816aaf47e3b4ea5c3e1101a60ddc6d75772a05bad567b2586695e8ed3a99188bc4a1f09ac5c0b6d75d6a9c4debf5e8fd3ac02b59b7c0daabd1da746e9918b1de4e037701a8cc3e1102bc9c046af0375205a6bd24a6c561f0d8060c6eb759abb4d7a99188ac0ab12b177fb9d2a816a9bd7a3f4d87c36e136eb24a6c6a2d14894361303b860c9c3757b7a05a6655e9253a971587c220783260f)) (b 332 (p 302 30 8 0x3d3734273d4727463d4f476161463d3d47373f2727172f0f0f73856ad6b2 0x31175b3d6ab6710debb7e1f2e2a31b10773860ce217afe5c54625fce179419c4a31bddd7b3a7c3ade54647af338a8c4ba9fce179419c4a31f0f7eb4dacf2710d753f9b2e16b3320ca323efd5b3a797c3ad46461cee753f9b2e16b3ca0ca32b0380bb9d4fe6cab5acf2831586c0e02ea6cb4d5a3e08ee753f95af21b04773a9a6ad790dfceeeafed9e1d6f223f9ddd5b3a7c237f3bbab674eb7847f56bf95189ead7cba313df9a17c3bbb3ab845dc83e4076fa9d1dcad35e925362b0f86e0c66d367b7a05a6bd24a6c561f0d8660ce03b6f40b557a3b4d87c36f2582e0bdaecb61addbe9746a1de5ca81699f4f2cb39af5322d158a43ee05f65b0d76f2816eb55a2c9619957a3b4ea6462296fb813) (p 332 31 8 0x7c4f4f73583f341958583747736a58378e6a8e6a58224f1961344f463f4f2f 0xc9666d96ab35529f4eb8540f28328cdcf65f1f993b9aaf258116cb55529f8338d62a3233f92c863d1977365529f70bc94665eaea6cb5542e179419464fab6756a687ca8c7c95c2f27128c5b4e0e15d4d96aaa60ee179389464e4aea6cb85acf283389464fab6756a7328c6fbf56ceae5d4d0d19192ba9b2d566ab552e179419c4a333256cb55529f4ea6540f27128cbccdb2d554a6dc3067128c9f76cead4d0f90d92c863332773a9b2d566ab552e179389467e3d1b8cbb9d4d954b85e4e2519798cbe4b218d4c9dcd96aab552e179389467e4b2390c79dcd954a85c2f251979ac8e431f8ecc9dcd55693964a9c21dd4d96ab8551067128c8c91e4163d1b8cbc5b2a970bc9c4a32b18773a9aaf2171775365a6e16b3c946462eee75365a6e1790febd9e1d6f2e2a31f1589badb2ab70ad9c447af46d6db885))) (b 424 (b 393 (p 363 30 7 0x11195ebdbb7b1ab0cf8cf5a588cf5e9f8cf5eabc2d35469f630f3 0x32b6628c3cb5e617ab6787ce8c5f56cead5d18bead9a9e1f3a31bd5b3a7c39946369aea6cb5552e1833cd464e9b218fc5db2d554a7e0cf3519790c7db2d554a7d3b0679a8cac85b2d554a7d3a99519190b6552a170bcd463db2a983b85e6a31b2f8fcc9ab0717496cb55529f83a7532a327496caa5430770bcc7d2266d954c1d46363d196caa60ea31bc3e5461e4ad96ac1dc2f2518f6cb5553077928c6c95c2f28338d463656cb6628c4c95eaeb6ca85c2f28338d46564aeb503c9462e4af575b6552a170bca0ce3519775b65c2a88338d463e4af575385e50671a8c8ca6430f7ab65a6a170b8c9c95eaea6cb55c2f28338d46564aea6cb55529f70a81e50671a8cc) (p 393 31 8 0x463f10220f3d462f460f17462f374f5847619758344f46584f222b17463d2b 0xd75dcd96aaa5429d1ff3d9a7973b33c23eac0ea9257907a306d96aaa60ee2518d94ba9b30651b81bc3faf668f83785c79d6d97128dc0de1fe80f5e8c2bd5b30671ac146e01fb3a73fc7462fd7ab674e878c6bd5b2d58338d60a370117ab65aaa98338d60a37013f5ebd9a9a1e3b0a322f575365aaa98338d60a37015a8ca642ea6cb559aa94fa75410671ac146e043217aba9b2d554a85c6a327067128dc0de172981b65a6b151b81bc4653036cb4d42b16f0f92b65aaa9792c5c4a3701392badb2d554bc9c4a3230679ac43a860cf35889e1a30b4d90bb9b2e179a8c7c85dd0770bcd463632ee6ba8c4)) (b 454 (p 424 30 7 0x356a6919127567cfb44e9d3af204236a2ebd79f6e42c46b184f99 0x371b5c0dfedd6ab3d3af258b80bdc6d7036eb559e9d4cbc962e02f6baeb553ac017036aa7532c7793807c0dc2b10fa73bc36226b6d34cac44eaf0d887ebe1b10eeb4db860c9c17d73bc36226765f86604eacecbf089eb9d99e1b1176e0752076375325869d4cb807d76a6dd6ab258ac14ea65e4e02fe76217ff5677cec45eeeaceccf98bdbcfd00fffab3bc3e76236c00ebf5daa36daacb4eb31e64ebaee6aaa53a99798faec85dcd96aaa53a997993b0d75f2db6ab2d3a9970b30ae8f16f87ae2642) (p 454 31 8 0xf0f170f6185a085616a4f343d463d7c732722464f344617274f2f0f2b61 0x7541f903d5f20b3a0ed765add2e877969a65bee02b6bb2d6eab4ba1c0ef2d54ebc9c6df701dbbd96bb55a5d0ef2db6ab25829d4cbc9c6df7023b9bedd4db6cb55529d4cdb598e36fb80ed75d4dd6ab25829d4cbc9c056ef65aad2e87796db5daa997017aebadb6d96aa7532f2235b4ebcdbee0175ba3b4d32df700dadd1da6cb4cb7dc03e8ed54ebcdbee01b73afd75b6d96aa75336d663cdbee0375faed1db6d76aa75336d79b7dc067ff5676604d6d3ae10f5b93be5a69d4cb847d6e4ef97634d3a997091adbb5bad34c8badd1e4eee69a65c23f773c2fceacef089aebe5b6d54ea65c2cc23bbab3b33c22ec41b4d3b065889b8dae06dd6ab3de4b171380a)))))
private def wt :DB:=let p:=packedRow (readWeight 10 6 307);(b 291 (b 194 (b 146 (p 98 48 7 0x1e651e938bb893cd866c82c892b319251206aabffdb9c17a73e9b0174ab75ea1a55d281a34d99405ce0d 0x4e82891281c12208a0483808240842210482121031102c289281c24928a289074420b04a10c21420c0a298208a0695505213889949455509251cc75282c88a4ca420aa422b18c2144174a6b5254b5294a5a90bac35b364db39ce730b565414851249070a2492a038444211444209f03230aa215423330aa0489129280eacccaa0a89891849289074654461281c18c1490820854809021042262942e05a1cc30c0984022180c32965a011870360251484620826208410842c18ad14581b06c96246416b1638362333534ca04866647740904cee4129128a50839651e17719c41288e20d4305955505094db490393262311241c10b0a88c451454314a5198ca05c3298250dc6a28a6529ca639c165052aa828928944926d280e249225240e50528295a55052aaa828102f785965605192db07282) (p 146 48 9 0x79b86c131a09064743f26cb46a27a083e410a870bb1c1105cba390607c6c23619c904a719888e00f1e0c558ab5705862170a834d411 0x25414685875285830c6ac18c6331540b2294462892901c24839128944936a03912492a03984ccc66c98121e390def493c61bdef4c9821a6a160b8a9244487043c823d860e25209006830819248c60490330208c0980c411218808c0d091199230518910a058882418c1519880914c108c6819840b6023088220842210c416098c1c982c186c33182130c6318d0c058922d20710d0888909088904e594142912c1c4244843088504444485881301d824438901687e0607e1f85a0ecfc1b0360487e0fc3f1f82d0b41f87e6c288584382a34d96983e646093220b2420911321114131049b31e44cca3501fc0d3335502a225148a26340e49249301d0d11026854b1c1c3a01a1a6060c2c40c0c18383871c32a07a408060c28204100811014288081e098c1c982c186c33182130c631a06c058002100201020204020102040404020a0a0c020411245288a25240f166b6d8390fca19bc6f17cc4b3cc625ea6059505c28924a44a4d3074a4a35232603c40c360630c0caaa90c260912c1863030c324b8d8068606303ca952a3c0aa2424495152aa830648191300fc0602283700c1c703381c7061c101021c2820406283e48b071149229249038471094aa82941418c1519880914c118d0330440b2a82)) (b 242 (p 194 48 9 0x1703c3e931b8dc42272b23ca40f34958b4cda311ce630181f47e3619064be3706824a836398893a43199c9103b1b8f8569b2d0709a3c 0x64f66966de072a0b22db4c1fe04f080402081012081f204009f3e041080788a5118a2494079985644c4a680e89129207144925180f8b222610a22132122420486150c630c32430208c08c0c41123026060d21c591131189190598824a82c60a88262024508468198c2182ea6153a21422411662c4090998494e8851109908a1025d174ba0e1071740e0ba085d117006182883800c0182d740d42a01645d00c016403001017444c044844ae80080e697c0c01579841130511130e697418444c10f0978c84464264422774440919862c48c18626304c330c6340c1724b4496a280e49149126240f29825229e71cee250810908c130820b22944624a12a440e112110892140484484422890129695051524a4b2104721098c61281609088884508824a0b0342122322442438867c7096663c89992901c241044120410882408212188220584a6da40e02243285143282041040a2106181058f9c1a40d98c98d8d9886f081204491089104241c30ea560c30b0c63842c198d40ba04102a02040d020a09028a05220a2940d084c84422cc841204910884cc44242821122121121098c673cf120f02c1825e63048960c30c60209818618c186903642224422154622222482091264b074108889109891109204a224948b2922a03) (p 242 49 8 0xd6218a25cb122e472e3b5d1b391f211a2d2e411f270f0d8a112b4a1119463e152224426e16360f1d140f25391f166b6111 0x21214001010841022181bf0100c041423f290820403f3fbf400f089666958178f386603b8f1cc9183c7f033e43d21980d2ccd52b02846a24414098303252630429ba050510d022040d1e51092260f1301ec9e7b25b607089825889028828812490a28a28838448883344411091411140aa8c112509194084a96aa051122099195108485a6c9073bebaa82aaaac0a4928a445a070a291463841cc90506688884821256a55414914524603a50528292414881290921428c914c143145292081a55052249125220e22124222240a8c30849541685b80f343619e1aab1b4184849022484484221224c07926de641d7659554144848884151844309142c154750f0618586329943182c45a07b6cbcde85b6c1ca82a66a54164241ca82c5b6d92c1c9425231149220f16dd2c1c25a07023084081042100a28a8286041a22a64cc142242c21226224092a82))) (b 388 (b 339 (p 291 48 8 0x2b2b3434b22b0f0f0f0f466a2b15732b4f2b4f612b3d2b3d3d2b462b0e0e190e1f4a326152d0dd7d0c215b1f23656a28 0xa38aa549a0946154a934126aa09666d4f168b9d154a9341689285350e86a4d2cb54c29d29025ba34da8a552a4d13a20aa549a098507080e0c1c10333cda8b382a952683d025ba3170cf36a2d10aa549a1740154a93413fec853f16e873ba04da845c9c154a934327d2a9526824f85ba09a8b2552a4d089ecaa549a093d1467e7238954a93422792dcf8ee763acf4aa549a153c154a93412742dcf0aa549a0d39954a93412702dce8aa549a0d3794672552a4d069b8aa549a0933cd8b3372a952683cd6552a4d04e90798199266171032b4b2c0a15154a1cf452428205c7104466304128862221823a4224a65a46609111112091120546088426044c309080e282140c901014818142856140a28312102450143c0a55c184418743aa450ae8c52d0743a74ae8d7440183ae83aa06823084a324e34068418842505c1118a40b9052d2b2a82862119a42244a6261121309da966413d3af8c824450264504230243c24509041246221242661088962426444084d212638d03) (p 339 49 8 0x2b7c4f223d34b23d3d343434a03d2b850f19172b34a92b4f974f342b2b3d22732b468e342b7c342b2b613d612b2b0f340f 0x9aa83372c8967e049b7e452051f36b0154a934999b6713300552a4d0c73322cd25dfc3b30aa549a18e663596552a4d2662d924bbd936f44c63de6f9784b2f9025bb1954a93499a764260aa549a4cc6b18aa549a18e66358a552a4d2662d86552a4d2662d84552a4d2662ee7555e9666c679c172ec5bb1dd2c9532a952688d8050ba954a9341abf2a95268257b55b99666c672e5cae36e34154a9343b780edf700b769a1574552a4d04ae4a0552a4d05ae1664db6d011f36a122aa05bb617129382a95268956e552a4d04ad8a16b26d98aa549a115a932d569b459d5aac4b5451f36b0154a93442b425a9140552a4d0c64564982a952682d5e552a4d04ab8aa549a0955942ca552a4d06d6e6d600eaa28588b763b0d38b9482a952686552552a4d04aa26c97b0154a9341ea7a8cd92e51af582a85ba822a8e552a4d0fa989b5f351645a94aa549a095212ebaa0265709b5bad5451f36319b51954a934318b51154a93412a12a95268253e9eaca72b0974b154a9342a9d9ad48aa549a0d4d936af564c23520552a4d0aa68aa549a094c954a934132a0d26502a952682e441)) (b 436 (p 388 48 9 0x471ccb0193083c684f3993c44171e8d01e0faa0d152973e038c26a1e8ac7a4f1a2808c3d4b8f45646158881e8e352386819079f0688e 0xc1499b240bacb763c76b89da32a95269333f0425ec4bbb02d6a4bc61d793f46675100d713b46552a4d2664e07a30b0225bc74a4ed1954a9343195fe07012a9526933168fd5971b0552a4d26646005d7fbe49ba72768caa549a4cccbf5e44ed1954a93431917d13f461fd98c2bdf3c552a4d26635e8552a4d2662fc01f78377184977f26e53444c63de6f896bc2f9028f9b582ea50c2bacb763d0e80bf8c2e2533b9e32954a93499cb76954a934998bb04d91f9426b6ca1852de48e58ece64f3c552a4d12bb0a1785f204b763ce1873ed4cf154a93499a175b78a1785f204b763c9954a934999bd00dd4bd9b9666cd82a95269332ae92865f344dcd96f32552a4d0bba166552a4d26635ce552a4d04b94a1982a9526835c84dcbe58aa549a4cc8b8caa549a4cc5b88999570137288f4a3626d60c2994aa549a4cd1b84977f32954a9341edfb2954a934998d6f614a1902de48e45c4a522a78e30154a93442dd26e44aa549a0d6e154a93412db26d971e552a4d07d166d5bb8896d1371a1f641b60b98b656291f36c45570f772a95269333ed467936fc506be18aa549a4ccbb5ca1786a618b9895f204b7632a95269333ed62a95269331659b985d506d3b1a3e6d832de14a1842a952693336d22a952693316d126df91f36c1b40b782655f4aa549a4ccf) (p 436 49 8 0x857ca04ffa73c4cd4658855873614fdf58853d4661974f8e19d62258cd5846467c344f6a2b4f85731022584673190f1034 0xccac65bf1b07c44cf06df6c552a4d26675030575f8899e0d713b46552a4d2666e6307de452c65bf09ca0d53267836fa52a952688e604cf07236e552a4d0892e21dfb196fbd2a39692a6b158761885e7e18215d17af236fa5d1954a9346f2f2ccda53d7dbebb46552a4d266665c57da16b985deef0f5058e149e4dd240edb5c652a95268ad1eff26e9e6ddc2849619db36c8fb25ced6b89fa32a95269335b2d2c93f46552a4d07bef6a57da6db5c552a4d09cb0b3366c7236fae7913b46552a4d266765723d73c89da32a952684c9710ebd8cb7d560edf4a552a4d0cca66c59eb6bb46552a4d2665651b7db6b8aa549a4cc8c94a1ac9b752465ce9be3510c2eec7a481d71389fa32a952686399b1926b4b24fd1954a9349993916b4b3366c6db5c4fd1994aa549a4cce92e33b72a952683497bae816f966c490f909779dcfd768caa549a4ccac811e5c33d4d83cd9b1674dc8d7154a93499a18f94b91ae2a9526933231e26bcd1e5c6c7236daed1e78aa549a4ccfc779015fe4dadeb0a10b47971b136e56a0bbc925ee791aed1954a93499af2ceab5c1e39ae7913b46552a4d0c64e364ce3d8cb7c68a977605ad4978c30ae09cb67b7d1954a9345a4b886fdebb7d2954a934271a2671502552a4d07c6497c4db954a9341f182bed38658e16a36da52a952693337172b154a9341716dbbc89da32a9526846284ce058cb7bedee94aa549a1725eeb7ef51313796949da32a9526845e24bdc932248a40e949da32a95268633b1245204b763de13376552a4d0c666220c97badc078858cb7b9dbe94aa549a1387a076e552a4d0c63e1c5b78bd5e5a52768caa549a18ccc375c17981c241c235c552a4d05))))
private theorem chk98:chunk atoms clauses wt 75 307 98 200:=cS (by decide +kernel)
private theorem chk298:chunk atoms clauses wt 75 307 298 187:=cS (by decide +kernel)
theorem cut {zH zP zQ zR zT zoPhi2 zY za zb zd ze zF zg zg1 zh zi zk zl zm zo zs zX zy zyy zzd:ℤ}
(h0:(ze>=0)) (h1:(ze<=1)) (h2:(zi>=0)) (h3:(zi<=ze)) (h4:(zb>=0)) (h6:(zH>=0)) (h7:(zH<=(ze-zi))) (h8:(za>=0)) (h9:(zh>=(-zi))) (h10:((za+zh)=((2*zo)+zy))) (h12:(zm>=0)) (h13:(zm<=(2*(zo+(2*zg))))) (h14:(((2*((zm+1)/2))-(2*zi))<=zk)) (h16:(zy>=0)) (h17:(zy<=1)) (h18:(zF>=0)) (h19:(zF<=1)) (h20:(zzd>=0)) (h21:(zo=((2*zd)+zF))) (h22:(zQ=(zd+(2*zg1)))) (h26:((-((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))+1))<=(4*zT))) (h28:(zg>=0)) (h29:(zg1>=0)) (h30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))) (h31:((zl%2)=zF)) (h34:(((zT+zk)+(3*zi))>=0)) (h35:((4*zR)>=(((-(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))-1)+ze))) (h37:(((((zo+zg)-za)-zR)-(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)) (h38:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ))))) (h39:(zyy>=0)) (h40:((zg=0)\/(zyy=0))) (h41:((2*zX)=(((zk+(4*zH))-(2*za))-(4*zR)))) (h42:((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))) (h45:(((zX>=zY)\/(zX>=0))/\((zY>=zX)\/(zY>=0))/\((zX<=0)\/(zY<=0)))) (h49:((zg1=0)\/(zzd=0))) (h50:(((ze>=(zy-(4*zyy)))\/(ze>=(4*(zg-zyy))))/\(((zy-(4*zyy))>=ze)\/((zy-(4*zyy))>=(4*(zg-zyy))))/\(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(zy-(4*zyy)))))) (h54:(zs=(max 0 (-zoPhi2)))) (h55:((zd+(2*zzd))>=(-zi))) (h57:((zm>0)->((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))<=((((((2*zQ)+(2*zyy))+za)+ze)-zi)-zm)))) (h58:(zd<=zP)) (h59:((zP+zd)>=0)) (h60:(((zP+zd)%2)=0)) (h61:((((zg-zi)-zR)-(((max 0 ((((zo+(2*zg))-((zm+1)/2))-zh)-zi))+1)/2))<=zP)) (h63:((((zy-(4*zyy))>=(zF-(4*zzd)))\/((zy-(4*zyy))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))/\(((zF-(4*zzd))>=(zy-(4*zyy)))\/((zF-(4*zzd))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))/\(((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zy-(4*zyy)))\/((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zF-(4*zzd)))))) (h64:((((2*(zzd+zR))>=(2*(zg1+zT)))\/((2*(zzd+zR))>=(2*zoPhi2)))/\(((2*(zg1+zT))>=(2*(zzd+zR)))\/((2*(zg1+zT))>=(2*zoPhi2)))/\(((2*zoPhi2)>=(2*(zzd+zR)))\/((2*zoPhi2)>=(2*(zg1+zT)))))) (h66:(((((((-zl)-zo)+(2*zg1))-(2*zg))>=((((2*zR)+zP)-zd)-(2*zg)))\/(((((-zl)-zo)+(2*zg1))-(2*zg))>=(2*zoPhi2)))/\((((((2*zR)+zP)-zd)-(2*zg))>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/(((((2*zR)+zP)-zd)-(2*zg))>=(2*zoPhi2)))/\(((2*zoPhi2)>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/((2*zoPhi2)>=((((2*zR)+zP)-zd)-(2*zg)))))) (h67:((((zP-zd)>=(2*(zg+zzd)))\/((zP-zd)>=(2*(zg1+zyy))))/\(((2*(zg+zzd))>=(zP-zd))\/((2*(zg+zzd))>=(2*(zg1+zyy))))/\(((2*(zg1+zyy))>=(zP-zd))\/((2*(zg1+zyy))>=(2*(zg+zzd)))))) (h68:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0)) (h69:(((zR-zT)%2)=0)) (h74:(((zR-zT)%4)=0))
 :0<=(((((((0+(zk*1))+(zs*(-2)))+(za*1))+(zd*1))+(zi*4))+((za%2)*(-1)))+(zP*1)):=by
 by_contra! bad
 let zdv0:ℤ:=((((za+ze)-zi)-zm)/2)
 let zdv1:ℤ:=((zm+1)/2)
 let zmm6:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zmm7:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zdv10:ℤ:=(zl/2)
 let zmm11:ℤ:=(max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))
 let zdv12:ℤ:=(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zdv13:ℤ:=(zh/4)
 let zdv14:ℤ:=(zo/2)
 let zdv15:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zmm16:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zmm17:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zmm18:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zdv19:ℤ:=((zP+zd)/2)
 let zmm20:ℤ:=(max 0 ((((zo+(2*zg))-((zm+1)/2))-zh)-zi))
 let zdv21:ℤ:=(((max 0 ((((zo+(2*zg))-((zm+1)/2))-zh)-zi))+1)/2)
 let zdv23:ℤ:=(za/2)
 let zdv24:ℤ:=((zR-zT)/2)
 let zdv26:ℤ:=(zX/2)
 let zdv29:ℤ:=((zR-zT)/4)
 let zdv30:ℤ:=((zR-zT)/8)
 refine close atoms clauses wt 298 75 307 186 chk298 rfl (b 23 (b 11 (b 5 (b 2 (b 1 (l zH) (l zP)) (b 3 (l zQ) (b 4 (l zR) (l zT)))) (b 8 (b 6 (l zoPhi2) (b 7 (l zY) (l za))) (b 9 (l zb) (b 10 (l zd) (l zdv0))))) (b 17 (b 14 (b 12 (l zdv1) (b 13 (l zdv10) (l zdv12))) (b 15 (l zdv13) (b 16 (l zdv14) (l zdv15)))) (b 20 (b 18 (l zdv19) (b 19 (l zdv21) (l zdv23))) (b 21 (l zdv24) (b 22 (l zdv26) (l zdv29)))))) (b 34 (b 28 (b 25 (b 24 (l zdv30) (l ze)) (b 26 (l zF) (b 27 (l zg) (l zg1)))) (b 31 (b 29 (l zh) (b 30 (l zi) (l zk))) (b 32 (l zl) (b 33 (l zm) (l zmm11))))) (b 40 (b 37 (b 35 (l zmm16) (b 36 (l zmm17) (l zmm18))) (b 38 (l zmm20) (b 39 (l zmm6) (l zmm7)))) (b 43 (b 41 (l zo) (b 42 (l zs) (l zX))) (b 44 (l zy) (b 45 (l zyy) (l zzd))))))) (Trace75.append chk98 ?_)
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/(-1)*zg1<0\/(-1)+(zF)<0\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)+(zF)\/0<=(-1)*zg1\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/(-1)*zg<0\/(-1)+(zy)<0\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)+(zy)\/0<=(-1)*ze\/0<=(-1)*zg\/False
  clear*-h30
  first | omega | grind only
 ·change 0<=zP+((-1)*zd+((-2)*zg+((-2)*zzd)))\/0<=zP+((-1)*zd+((-2)*zg1+((-2)*zyy)))\/False
  clear*-h67
  first | omega | grind only
 ·change 0<=(-1)*zP+((-2)*zR+(2*zoPhi2+(zd+(2*zg))))\/0<=2*zoPhi2+(2*zg+((-2)*zg1+(zl+(zo))))\/False
  clear*-h66
  first | omega | grind only
 ·change 0<=(-1)*zR+(zoPhi2+((-1)*zzd))\/0<=(-1)*zT+(zoPhi2+((-1)*zg1))\/False
  clear*-h64
  first | omega | grind only
 ·change 0<=(-2)*zP+(2*zd+(zF+(4*zyy)))\/0<=zF+((-1)*zy+(4*zyy+((-4)*zzd)))\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-1)*zdv1+(2*zg+((-1)*zh+((-1)*zi+((-1)*zmm20+(zo)))))\/0<=(-1)*zmm20\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zm\/0<=2*zQ+(za+(ze+((-1)*zi+((-1)*zm+((-1)*zmm18+(2*zyy))))))\/False
  clear*-h57
  first | omega | grind only
 ·change 0<=(-1)*ze+(zmm18+((-1)*zo+((-2)*zyy)))\/0<=(-1)*zmm17+(zmm18)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zdv1+((-2)*ze+(zi+(zmm16)))\/0<=(-1)*zdv15+(zmm16)\/False
  clear * -
  first | omega | grind only
 ·change (-1)*zoPhi2<0\/0<=(-1)*zoPhi2+((-1)*zs)\/False
  clear*-h54
  first | omega | grind only
 ·change 0<=(-1)*zs\/0<=(-1)*zoPhi2\/False
  clear*-h54
  first | omega | grind only
 ·change 0<=(-1)*ze+(4*zg+((-4)*zyy))\/0<=4*zg+((-1)*zy)\/False
  clear*-h50
  first | omega | grind only
 ·change 0<=(-1)*zg1\/0<=(-1)*zzd\/False
  clear*-h49
  first | omega | grind only
 ·change 0<=(-1)*zY\/0<=(-1)*zX\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=zY\/0<=zY+((-1)*zX)\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=(-1)*zg\/0<=(-1)*zyy\/False
  clear*-h40
  first | omega | grind only
 ·change 0<=(-1)*zg\/0<=2*zQ+(za+(ze+((-1)*zi+((-1)*zm))))\/False
  clear*-h38
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zdv1+((-1)*ze+(2*zg+(zi+((-1)*zmm11+(zo))))))\/0<=(-1)*zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(3*zi+((-1)*zmm7))\/0<=zmm6+((-1)*zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-1)*zh+(2*zi+(2*zm+((-1)*zmm6))))\/0<=(-1)*ze+(4*zi+(4*zm+((-1)*zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)+((-1)*zP+((-1)*zd+((-2)*zdv23+((-4)*zi+((-1)*zk+(2*zs))))))\/False
  clear*-bad
  first | omega | grind only
 ·change 0<=7+((-1)*zR+(zT+(8*zdv30)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-8)*zdv30))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(4*zdv29))\/False
  clear*-h74
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-4)*zdv29))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(2*zdv26+((-1)*zX))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv26+(zX)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(2*zdv24))\/False
  clear*-h69
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-2)*zdv24))\/False
  clear * -
  first | omega | grind only
 ·change 0<=3*zP+((-6)*zb+(11*zd+(2*zdv23+(28*zi+(6*zk+((-4)*zl+((-4)*zo+((-2)*zs))))))))\/False
  clear*-h68
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv23))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-2)*zdv23)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zP+(zR+(zdv21+((-1)*zg+(zi))))\/False
  clear*-h61
  first | omega | grind only
 ·change 0<=2*zdv21+((-1)*zmm20)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-2)*zdv21+(zmm20))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm20\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv1+((-2)*zg+(zh+(zi+(zmm20+((-1)*zo)))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zP+((-1)*zd+(2*zdv19))\/False
  clear*-h60
  first | omega | grind only
 ·change 0<=zP+(zd+((-2)*zdv19))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zP+(zd)\/False
  clear*-h59
  first | omega | grind only
 ·change 0<=zP+((-1)*zd)\/False
  clear*-h58
  first | omega | grind only
 ·change 0<=1+((-1)*za+((-1)*zmm16+(zmm17)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(2*zdv15+((-3)*ze+(3*zi)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(za+((-2)*zdv15+(3*ze+((-3)*zi))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zd+(zi+(2*zzd))\/False
  clear*-h55
  first | omega | grind only
 ·change 0<=1+(2*zdv14+((-1)*zo))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv14+(zo)\/False
  clear * -
  first | omega | grind only
 ·change 0<=3+(4*zdv13+((-1)*zh))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-4)*zdv13+(zh)\/False
  clear * -
  first | omega | grind only
 ·change 0<=4*zR+(2*zY+(2*za+((-2)*zg+(zl+((-1)*zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zR+((-2)*zY+((-2)*za+(2*zg+((-1)*zl+(zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zH+(4*zR+(2*za+((-1)*zk+(2*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=4*zH+((-4)*zR+((-2)*za+(zk+((-2)*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=zyy\/False
  clear*-h39
  first | omega | grind only
 ·change 0<=zQ+(zR+(za+(zdv12+((-1)*zg+((-1)*zo)))))\/False
  clear*-h37
  first | omega | grind only
 ·change 0<=1+((-2)*zdv12+(zmm11))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zdv1+(ze+((-2)*zg+((-1)*zi+(zmm11+((-1)*zo))))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(4*zR+((-1)*ze+(zmm7)))\/False
  clear*-h35
  first | omega | grind only
 ·change 0<=zT+(3*zi+(zk))\/False
  clear*-h34
  first | omega | grind only
 ·change 0<=(-2)*zdv10+((-1)*zF+(zl))\/False
  clear*-h31
  first | omega | grind only
 ·change 0<=2*zdv10+(zF+((-1)*zl))\/False
  clear*-h31
  first | omega | grind only
 ·change 0<=1+(2*zdv10+((-1)*zl))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zg1\/False
  clear*-h29
  first | omega | grind only
 ·change 0<=zg\/False
  clear*-h28
  first | omega | grind only
 ·change 0<=1+(4*zT+(zmm7))\/False
  clear*-h26
  first | omega | grind only
 ·change 0<=(-1)*zmm6+(zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+((-3)*zi+(zmm7))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(zh+((-2)*zi+((-2)*zm+(zmm6))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+((-4)*zi+((-4)*zm+(zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zQ+(zd+(2*zg1))\/False
  clear*-h22
  first | omega | grind only
 ·change 0<=(-2)*zd+((-1)*zF+(zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=2*zd+(zF+((-1)*zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=zzd\/False
  clear*-h20
  first | omega | grind only
 ·change 0<=1+((-1)*zF)\/False
  clear*-h19
  first | omega | grind only
 ·change 0<=zF\/False
  clear*-h18
  first | omega | grind only
 ·change 0<=1+((-1)*zy)\/False
  clear*-h17
  first | omega | grind only
 ·change 0<=zy\/False
  clear*-h16
  first | omega | grind only
 ·change 0<=(-2)*zdv1+(2*zi+(zk))\/False
  clear*-h14
  first | omega | grind only
 ·change 0<=2*zdv1+((-1)*zm)\/False
  clear * -
  first | omega | grind only
 ·change 0<=4*zg+((-1)*zm+(2*zo))\/False
  clear*-h13
  first | omega | grind only
 ·change 0<=zm\/False
  clear*-h12
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv0+((-1)*ze+(zi+(zm)))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-2)*zdv0+(ze+((-1)*zi+((-1)*zm))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zh+((-2)*zo+((-1)*zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zh+(2*zo+(zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=zh+(zi)\/False
  clear*-h9
  first | omega | grind only
 ·change 0<=za\/False
  clear*-h8
  first | omega | grind only
 ·change 0<=(-1)*zH+(ze+((-1)*zi))\/False
  clear*-h7
  first | omega | grind only
 ·change 0<=zH\/False
  clear*-h6
  first | omega | grind only
 ·change 0<=zb\/False
  clear*-h4
  first | omega | grind only
 ·change 0<=ze+((-1)*zi)\/False
  clear*-h3
  first | omega | grind only
 ·change 0<=zi\/False
  clear*-h2
  first | omega | grind only
 ·change 0<=1+((-1)*ze)\/False
  clear*-h1
  first | omega | grind only
 ·change 0<=ze\/False
  clear*-h0
  first | omega | grind only
end Bill80xuDgTTb0
namespace Bill80xuDgPPa0
private def atoms:At:=(b 119 (b 59 (b 29 (b 14 (b 7 (b 3 (b 1 (l (v 25)) (b 2 (l (C 1 (M0 (-1) 25))) (l (v 30)))) (b 5 (b 4 (l (V 25 (M0 (-1) 30))) (l (M (-1) 8 (v 30)))) (b 6 (l (v 0)) (l (M (-1) 0 (V 25 (M0 (-1) 30))))))) (b 10 (b 8 (l (v 7)) (b 9 (l (V 29 (v 30))) (l (M (-1) 7 (M (-1) 29 (M 2 44 (v 49))))))) (b 12 (b 11 (l (V 7 (V 29 (M (-2) 44 (M0 (-1) 49))))) (l (v 33))) (b 13 (l (M 4 27 (M (-1) 33 (M0 2 44)))) (l (C 1 (M (-2) 10 (v 33)))))))) (b 21 (b 17 (b 15 (l (M 2 10 (M0 (-1) 33))) (b 16 (l (M (-2) 10 (M 2 30 (v 31)))) (l (v 49)))) (b 19 (b 18 (l (C 1 (M0 (-1) 49))) (l (v 26))) (b 20 (l (C 1 (M0 (-1) 26))) (l (v 52))))) (b 25 (b 23 (b 22 (l (M 2 9 (V 26 (M0 (-1) 44)))) (l (M (-2) 9 (M (-1) 26 (v 44))))) (b 24 (l (M (-1) 2 (V 9 (M0 2 28)))) (l (V 2 (M (-1) 9 (M0 (-2) 28)))))) (b 27 (b 26 (l (M 2 3 (V 7 (V 30 (M0 (-1) 40))))) (l (V 7 (V 10 (M (-2) 27 (V 41 (M0 (-1) 44))))))) (b 28 (l (v 41)) (l (C 1 (M (-2) 24 (v 41))))))))) (b 44 (b 36 (b 32 (b 30 (l (V 2 (V 3 (V 7 (V 24 (M (-1) 27 (M0 (-1) 44))))))) (b 31 (l (V 25 (M (-4) 30 (M (-4) 33 (v 42))))) (l (M (-1) 7 (V 29 (M (-2) 30 (M (-2) 33 (v 42)))))))) (b 34 (b 33 (l (M (-1) 7 (M (-3) 30 (v 43)))) (l (C 1 (M 4 4 (v 43))))) (b 35 (l (v 27)) (l (v 28))))) (b 40 (b 38 (b 37 (l (V 4 (M 3 30 (v 31)))) (l (C 1 (M 4 3 (M (-1) 25 (v 43)))))) (b 39 (l (V 7 (V 10 (V 25 (M (-2) 27 (M (-1) 30 (V 34 (M0 (-1) 44)))))))) (l (v 34)))) (b 42 (b 41 (l (C 1 (M (-2) 11 (v 34)))) (l (V 2 (V 3 (V 7 (V 11 (M (-1) 27 (M0 (-1) 44)))))))) (b 43 (l (v 50)) (l (M 4 0 (M (-4) 3 (M (-2) 7 (V 31 (M0 (-2) 48)))))))))) (b 51 (b 47 (b 45 (l (M (-4) 0 (M 4 3 (M 2 7 (M (-1) 31 (M0 2 48)))))) (b 46 (l (M (-4) 3 (M (-2) 6 (M (-2) 7 (M 2 27 (M (-1) 32 (v 44))))))) (l (M 4 3 (M 2 6 (M 2 7 (M (-2) 27 (V 32 (M0 (-1) 44))))))))) (b 49 (b 48 (l (M (-2) 3 (V 4 (M (-1) 7 (M 2 27 (V 44 (M0 (-1) 46))))))) (l (M 2 3 (M (-1) 4 (V 7 (M (-2) 27 (M (-1) 44 (v 46)))))))) (b 50 (l (M (-1) 3 (M (-1) 7 (V 27 (V 44 (V 50 (M0 (-1) 51))))))) (l (V 3 (V 7 (M (-1) 27 (M (-1) 44 (M (-1) 50 (v 51)))))))))) (b 55 (b 53 (b 52 (l (M (-4) 12 (v 29))) (l (C 3 (M 4 12 (M0 (-1) 29))))) (b 54 (l (M (-2) 13 (v 44))) (l (C 1 (M 2 13 (M0 (-1) 44)))))) (b 57 (b 56 (l (V 9 (V 30 (M0 2 52)))) (l (V 25 (V 44 (M0 2 50))))) (b 58 (l (C 1 (V 7 (M (-2) 14 (M 3 25 (M0 (-3) 30)))))) (l (M (-1) 7 (M 2 14 (M (-3) 25 (M0 3 30))))))))))) (b 89 (b 74 (b 66 (b 62 (b 60 (l (V 14 (M0 (-1) 35))) (b 61 (l (V 10 (M 2 25 (M (-1) 30 (M0 (-1) 35))))) (l (C 1 (M (-1) 7 (M (-1) 35 (v 36))))))) (b 64 (b 63 (l (v 36)) (l (V 36 (M0 (-1) 37)))) (b 65 (l (V 25 (M (-1) 37 (V 44 (M0 2 50))))) (l (V 1 (M0 (-1) 9)))))) (b 70 (b 68 (b 67 (l (V 1 (v 9))) (l (V 10 (M (-2) 27 (V 29 (V 30 (V 38 (M0 (-1) 44)))))))) (b 69 (l (v 38)) (l (C 1 (M (-2) 15 (v 38)))))) (b 72 (b 71 (l (V 1 (V 3 (V 15 (M (-1) 27 (v 30)))))) (l (V 28 (M0 (-1) 39)))) (b 73 (l (V 1 (M (-1) 9 (M0 (-2) 39)))) (l (V 7 (M0 (-2) 16))))))) (b 81 (b 77 (b 75 (l (C 1 (M (-1) 7 (M0 2 16)))) (b 76 (l (M 3 1 (M (-6) 8 (M 11 9 (M 2 16 (M 28 30 (M 6 31 (M (-4) 32 (M (-4) 44 (M0 (-2) 45)))))))))) (l (V 3 (M (-1) 4 (M0 (-2) 17)))))) (b 79 (b 78 (l (M (-1) 3 (V 4 (M0 2 17)))) (l (M (-2) 18 (V 46 (v 48))))) (b 80 (l (M 2 18 (M (-1) 46 (M0 (-1) 48)))) (l (M (-2) 19 (v 48)))))) (b 85 (b 83 (b 82 (l (C 1 (M 2 19 (M0 (-1) 48)))) (l (M (-2) 19 (M (-1) 27 (V 47 (V 48 (V 50 (v 51)))))))) (b 84 (l (C 1 (M (-1) 6 (M0 2 20)))) (l (M (-2) 20 (M (-1) 27 (V 47 (V 48 (V 50 (v 51))))))))) (b 87 (b 86 (l (M (-2) 21 (V 27 (M0 (-1) 50)))) (l (C 1 (M 2 21 (M (-1) 27 (v 50)))))) (b 88 (l (M (-2) 21 (v 47))) (l (V 3 (M (-1) 4 (M0 (-64) 22))))))))) (b 104 (b 96 (b 92 (b 90 (l (M (-1) 3 (V 4 (M0 64 22)))) (b 91 (l (M (-2) 23 (v 28))) (l (M 2 23 (M0 (-1) 28))))) (b 94 (b 93 (l (C (-1) (M (-1) 1 (M 2 8 (M (-3) 9 (M (-2) 16 (M (-11) 30 (M (-3) 31 (M 5 45 (M (-1) 47 (M0 (-2) 50))))))))))) (l (M (-1) 10 (v 40)))) (b 95 (l (M (-2) 27 (V 33 (V 40 (M0 (-1) 44))))) (l (M (-1) 7 (M (-1) 10 (M 2 27 (M (-1) 41 (v 44))))))))) (b 100 (b 98 (b 97 (l (M0 (-1) 41)) (l (V 7 (M (-1) 29 (M 2 30 (M 2 33 (M0 (-1) 42))))))) (b 99 (l (M (-1) 25 (M 4 30 (M 4 33 (M0 (-1) 42))))) (l (V 7 (M 3 30 (M0 (-1) 43)))))) (b 102 (b 101 (l (V 42 (M0 (-1) 43))) (l (M (-1) 7 (M (-1) 10 (M (-1) 25 (M 2 27 (V 30 (M (-1) 34 (v 44))))))))) (b 103 (l (M0 (-1) 34)) (l (M0 (-1) 27)))))) (b 111 (b 107 (b 105 (l (M 2 2 (V 7 (V 25 (M (-1) 30 (M0 (-1) 33)))))) (b 106 (l (M0 (-1) 50)) (l (M (-1) 6 (v 48))))) (b 109 (b 108 (l (v 48)) (l (v 6))) (b 110 (l (V 6 (M0 (-1) 48))) (l (M0 (-1) 6))))) (b 115 (b 113 (b 112 (l (M0 (-1) 48)) (l (M0 (-1) 28))) (b 114 (l (M0 (-1) 52)) (l (V 25 (M (-4) 27 (M0 4 50)))))) (b 117 (b 116 (l (V 25 (M (-1) 49 (M0 4 50)))) (l (V 25 (M (-1) 26 (M0 4 52))))) (b 118 (l (V 25 (M (-4) 28 (M0 4 52)))) (l (M0 (-1) 45))))))))) (b 179 (b 149 (b 134 (b 126 (b 122 (b 120 (l (M0 (-1) 5)) (b 121 (l (M (-1) 5 (M0 (-1) 45))) (l (M (-1) 10 (M (-2) 25 (V 30 (v 35))))))) (b 124 (b 123 (l (M (-1) 14 (v 35))) (l (C (-1) (V 7 (V 35 (M0 (-1) 36)))))) (b 125 (l (M0 (-1) 36)) (l (M (-1) 25 (V 37 (M (-1) 44 (M0 (-2) 50)))))))) (b 130 (b 128 (b 127 (l (M (-1) 36 (v 37))) (l (M0 (-1) 33))) (b 129 (l (M 2 2 (V 7 (V 25 (M (-1) 30 (M (-1) 33 (M (-1) 37 (M0 2 50)))))))) (l (M (-1) 10 (M 2 27 (M (-1) 29 (M (-1) 30 (M (-1) 38 (v 44))))))))) (b 132 (b 131 (l (M0 (-1) 38)) (l (M (-1) 27 (v 39)))) (b 133 (l (M (-1) 28 (v 39))) (l (M (-2) 1 (M 2 9 (V 49 (M0 4 52))))))))) (b 141 (b 137 (b 135 (l (M (-1) 26 (V 49 (M (-4) 50 (M0 4 52))))) (b 136 (l (M 2 1 (M (-2) 9 (M (-1) 26 (M0 (-4) 50))))) (l (M 2 1 (M (-2) 9 (M (-1) 49 (M0 (-4) 52))))))) (b 139 (b 138 (l (M (-1) 3 (V 5 (M0 (-1) 52)))) (l (M (-1) 4 (V 5 (M0 (-1) 28))))) (b 140 (l (M (-1) 1 (M (-2) 4 (M 2 5 (V 9 (M0 2 50)))))) (l (M 2 5 (V 32 (V 44 (M 2 50 (M0 (-2) 52))))))))) (b 145 (b 143 (b 142 (l (M (-1) 1 (M (-2) 3 (V 9 (M 2 28 (M (-1) 32 (M0 (-1) 44))))))) (l (M (-2) 5 (M (-2) 27 (M 2 28 (M (-1) 32 (M0 (-1) 44))))))) (b 144 (l (M (-1) 1 (M (-2) 3 (M 2 5 (V 9 (M0 2 27)))))) (l (M 2 5 (M 2 27 (M (-2) 28 (V 32 (v 44)))))))) (b 147 (b 146 (l (V 1 (M (-1) 9 (M (-2) 27 (M0 (-2) 52))))) (l (V 1 (M (-1) 9 (M (-2) 28 (M0 (-2) 50)))))) (b 148 (l (M (-1) 1 (V 9 (M 2 28 (M0 2 50))))) (l (M (-1) 27 (V 28 (V 50 (M0 (-1) 52)))))))))) (b 164 (b 156 (b 152 (b 150 (l (C (-1) (v 49))) (b 151 (l (M0 (-1) 25)) (l (C (-1) (v 26))))) (b 154 (b 153 (l (C (-2) (v 8))) (l (C (-1) (M 2 30 (V 31 (M0 (-1) 33)))))) (b 155 (l (M0 (-1) 8)) (l (C (-1) (v 7)))))) (b 160 (b 158 (b 157 (l (C (-3) (M0 (-1) 31))) (l (C (-2) (v 7)))) (b 159 (l (C 1 (v 31))) (l (v 3)))) (b 162 (b 161 (l (v 16)) (l (M0 (-1) 10))) (b 163 (l (M (-1) 24 (v 41))) (l (C 1 (M (-1) 14 (V 25 (M (-1) 30 (v 44)))))))))) (b 171 (b 167 (b 165 (l (C (-1) (v 23))) (b 166 (l (M (-1) 6 (v 20))) (l (V 1 (M (-1) 9 (V 21 (M (-1) 23 (M (-1) 27 (V 28 (M (-2) 39 (v 50))))))))))) (b 169 (b 168 (l (C (-1) (M (-1) 23 (v 28)))) (l (C (-2) (v 27)))) (b 170 (l (M 2 5 (V 21 (M (-1) 23 (V 32 (V 44 (M 2 50 (M0 (-1) 52)))))))) (l (M (-1) 8 (V 12 (v 30))))))) (b 175 (b 173 (b 172 (l (C (-1) (v 0))) (l (V 21 (M (-1) 27 (v 50))))) (b 174 (l (M (-1) 11 (v 34))) (l (C (-1) (v 9))))) (b 177 (b 176 (l (C (-1) (v 15))) (l (M (-1) 7 (V 9 (M0 2 16))))) (b 178 (l (C (-1) (M (-1) 8 (V 9 (v 30))))) (l (M 3 4 (M (-1) 30 (M (-1) 33 (v 42))))))))))) (b 209 (b 194 (b 186 (b 182 (b 180 (l (M (-1) 13 (V 29 (V 30 (M0 (-1) 44))))) (b 181 (l (C (-1) (M 2 4 (V 8 (M (-2) 9 (M (-1) 16 (M (-1) 25 (M (-1) 28 (M (-2) 30 (M (-1) 31 (M 2 33 (M 2 45 (M0 (-1) 50))))))))))))) (l (C (-1) (V 14 (M (-1) 25 (v 30))))))) (b 184 (b 183 (l (M (-1) 7 (V 14 (V 16 (M (-1) 25 (v 30)))))) (l (M (-1) 3 (V 5 (M (-1) 7 (M (-1) 9 (M (-1) 10 (V 16 (M (-1) 26 (V 27 (M (-1) 28 (M 3 30 (V 31 (v 44)))))))))))))) (b 185 (l (M0 (-1) 44)) (l (C (-1) (M (-1) 13 (v 44))))))) (b 190 (b 188 (b 187 (l (V 4 (M (-1) 8 (V 30 (v 33))))) (l (v 20))) (b 189 (l (V 1 (V 9 (V 13 (M0 (-1) 44))))) (l (M 4 3 (M (-1) 22 (M (-1) 25 (v 42))))))) (b 192 (b 191 (l (C (-1) (M (-1) 12 (V 29 (v 30))))) (l (V 4 (V 22 (M 2 30 (v 31)))))) (b 193 (l (C (-1) (v 18))) (l (C (-2) (v 9))))))) (b 201 (b 197 (b 195 (l (C 1 (v 4))) (b 196 (l (C (-3) (v 31))) (l (M (-1) 14 (V 25 (M (-1) 30 (V 44 (v 49)))))))) (b 199 (b 198 (l (C (-1) (V 9 (v 26)))) (l (V 21 (v 50)))) (b 200 (l (M (-1) 12 (v 29))) (l (C (-1) (M0 (-1) 44)))))) (b 205 (b 203 (b 202 (l (v 9)) (l (M (-2) 7 (V 14 (M 2 16 (V 25 (M (-1) 35 (V 36 (M (-1) 37 (V 44 (M0 2 50))))))))))) (b 204 (l (C (-4) (v 7))) (l (C (-1) (v 21))))) (b 207 (b 206 (l (M (-1) 4 (V 5 (M 2 21 (M (-2) 23 (M (-2) 27 (V 28 (M0 2 50)))))))) (l (C (-1) (v 30)))) (b 208 (l (C (-1) (V 21 (v 50)))) (l (C 1 (M (-1) 7 (V 12 (M0 2 16)))))))))) (b 224 (b 216 (b 212 (b 210 (l (M 2 0 (M (-3) 3 (V 5 (M (-1) 7 (V 9 (M (-1) 14 (M 2 25 (V 27 (M (-1) 28 (V 31 (M0 (-1) 48)))))))))))) (b 211 (l (C (-1) (V 8 (M (-2) 9 (M (-1) 16 (M (-2) 28 (M (-4) 30 (M (-1) 31 (M 2 45 (M (-2) 50 (v 52))))))))))) (l (C (-3) (v 7))))) (b 214 (b 213 (l (C 1 (M (-1) 7 (v 16)))) (l (C (-3) (V 8 (M (-2) 9 (M (-1) 21 (M (-1) 28 (M (-4) 30 (M (-1) 31 (M 2 45 (M0 (-2) 50))))))))))) (b 215 (l (C (-2) (v 21))) (l (C (-2) (v 23)))))) (b 220 (b 218 (b 217 (l (C (-3) (v 21))) (l (C (-1) (V 7 (M (-1) 8 (M0 (-1) 15)))))) (b 219 (l (C (-3) (v 23))) (l (C (-4) (v 21))))) (b 222 (b 221 (l (C (-1) (v 22))) (l (C (-22) (M0 (-1) 3)))) (b 223 (l (C 6 (M (-3) 0 (M 3 3 (V 4 (V 7 (M (-1) 19 (M 16 22 (M 2 30 (M0 2 48)))))))))) (l (C (-22) (v 28))))))) (b 231 (b 227 (b 225 (l (M (-1) 0 (V 5 (M (-2) 10 (V 14 (M (-1) 15 (M (-1) 18 (M (-2) 25 (M 2 27 (M (-1) 28 (M 4 30 (V 31 (v 48))))))))))))) (b 226 (l (C 1 (M (-1) 1 (M (-1) 3 (M (-1) 7 (V 8 (M (-1) 21 (M (-1) 23 (V 27 (V 28 (M0 (-2) 30))))))))))) (l (C (-12) (v 21))))) (b 229 (b 228 (l (C (-23) (M0 (-1) 3))) (l (C (-2) (V 16 (v 29))))) (b 230 (l (V 3 (M 3 4 (v 43)))) (l (C (-1) (V 8 (M (-1) 16 (V 28 (M (-4) 30 (M (-1) 31 (M0 2 45))))))))))) (b 235 (b 233 (b 232 (l (M (-1) 0 (V 3 (V 16 (v 19))))) (l (V 8 (M (-2) 9 (M (-1) 16 (M (-1) 27 (M (-4) 30 (M (-1) 31 (M0 2 45))))))))) (b 234 (l (M 4 4 (V 22 (v 43)))) (l (C (-1) (M (-1) 3 (V 4 (V 17 (v 28)))))))) (b 237 (b 236 (l (V 3 (V 13 (M (-1) 25 (v 30))))) (l (C 1 (M 3 3 (V 9 (M (-1) 25 (V 29 (V 43 (M0 (-1) 44))))))))) (b 238 (l (C 1 (V 1 (M 2 3 (M 2 9 (M (-1) 25 (V 29 (M (-1) 30 (V 43 (M0 (-2) 44)))))))))) (l (C (-2) (M0 (-1) 3)))))))))))
private def clauses :DB:=let p:=packedRow (readClause 10 6);(b 507 (b 253 (b 126 (b 63 (b 31 (p 0 31 4 0xeeeeeeeeeeeeeeeddddddddccccbba8 0x3e01f407c01ec07a01e407801dc07601d407401cc07201c407001f80f807a03c01d80e807203801f01e01d01c01e038070181) (p 31 32 4 0xfffffffffffffffffffffffffffffffe 0x7e01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038007f01)) (b 94 (p 63 31 5 0x62108421084210842108421084210842108420f 0x6f2e816e00ed80ed00ec80ec00eb80eb00ea80ea00e980e900e880e800e780e700e680e600e580e500e480e400e380e300e280e200e180e100e080e000ff01) (p 94 32 6 0xb2cb2c69a69a69a69a69a698618618618618618618618618 0x32f70cb00612e0974b006132b67cb00612ce964a80613289302c92440b208f02c72340b188b02c52240b108702c32140b088302c12040b007f02fe7d02fc7b02fa7902f87782f77602f57402f37202f17002ef6e02ed6c02eb6a02e96702e86702e66502e46302e26102e05f02))) (b 189 (b 157 (p 126 31 9 0x3c9aee0160b0c44723c122d0474b5de435160f86a233108c46201194046231191c6a2c 0xd0572af56a5e371542bc4aa4b24cd48e4364b1456ff098440f1c07cba546b415cabd5b1541bc4aa499a91c8a43638fc7a2b0b84e5d2a01b20beb3415cabd2f218aa0de2d92d92c933523b2586217f8541b576780cc41b579681426b0ad2ab3c25f27b799cc3a1706d5de805157c9edea7506d5c1e1ec920b15fe0dab83c3e82b954a9e3b1541bc4c65d2b92c93352390d92c315bfc261196d5a5cce95310e682b954a9e3b1542bc5be632e95da2499a91c86c9628fc5e2b7f84c1a09ab4b99d2a3da5d0572a990c5506f16c98cb657259266a4721b25862b10bfc2a11ab4b99ec439a5d0572a94bc862af16c98cba572491c86c9628b44a197f8340f2d0799d0572af56c862a8378b7cb6592a9266a471587c3a1705b725ccf2fa5d0572a98ec550af16c98cba5724cd48e4364b1456197f836ac0f974b0d6a8699a8441217310481c0613525aab643191486d3ea0b784c182e9cb57003d316aad91a451e55628f4522b4a53b741e90b77003edef6c03c8e3f1207a31cda6551184c220311a20e46e0f420dbfc1e80950783cde7d3c9d4e269300f9a4ca6c0f9805cd265307f04) (p 157 32 9 0x1f08d54745511cfa471a88e1b048b4363f042cc107d0d313821a238235c7c237daa966e9 0x36a3ab147a079b86ca64b2207b4a564b1780bf4f6f53abc5a62f0f87412079bb8496d3418abc4aad11787c3a099b38466cb415cabd5b258abc5c655689258a2f04cb6453625a13cce6017a016741f68b2ae55ead92c5506f124b165ace1bb30842a1135816741f6421b247b2d0ba1875fc0eb957ab52b238ec55e25d2b95493352390d92c3158a4261104cb6acda9733a54c43ba9d0572b757c762af16c96ca651659266a4364b145e2b1487412078b3301f2e395cabd5a9591c862f0978b64b6d36894ca2cb24cd486c9628bc56290e8265b06664b8f69b415cadd5ead90c5e2b0778b64b65328b2c933521b258a2f1587412076603e5c7763b0d6d72af56a56431546a2e06f16c96caa53669266a4364b145e2d128843a150881cfec761af56e82b957ab52b218aa35e2d92d954a6cd24cd486c9628bc5a250c81ce6c5351584c22099bcba5427615cabd5b238ac24e26f78b4486c962b046a2f168943e13088265b0602cda5472cd26afe5a056006d869b45a0ae56eaf56c862b0778b64b65524cd486c9628ed822f1586412079b4b8eec1414a8ac261103cb65d2a15aed6572af4ac862a8378b64b64b24cd48e4364b0c42150882406c431aed6572af4ac862a8d45c0de2d92d9266a4721b258a2b108742a110481e092e679dd7d170507acd0572af91c862af16c96ca651659266a4364b145e2b148741207664f81f2e39af576b7595cabd2e9590c551af16c96ca6cd24cd48a2f16894125f5c158665ccf7f06d68a24f07a0ae55ead91c862af16d96cb255689266a47178ac521308cb4172e674a9fc6f59a0ae55f2390c55e2d92dcfc9247158a4120f9712d6682b957c862a8541bc5b65b2c9266a471582e5ccf27a0ae55ead8dc550a837895496499a91c86c9618adfe1308c725d2a6219)) (b 221 (p 189 32 9 0x23b5df70474acca0e0823a51e6b2c8b1c0ce2cb15663e310f846d723a18d62c119ac58ce 0xdc4261103cb66f2a0fb8d9682b957ab6471584bc4aad124b145e2909844120796c1a545f65a0ae55ead91c562707479c4def1299459649628bc56270e8240f2d66338dee365add0572af56c8e2b1337bc4aa53669258a2f1589c3213088240f2d674a8e6e365a6d0572b757ab52f218ac1de255689258a2f0c84c220903cb6546771acd0572af429bdc6ed649058a1f0e86412010283c9ee2cb0e85c0ecc07b3c4682b954a9d2e8531974af3f76b0c56270f8743217088265b5602b10c6b759a0ae55ea953c6d0a632e95ca6cd76b2482c51787c3a190b824035602b84e6b7415caa54f1d4298cba5729b35da2f1589c3e1d0c85c12eeab015c26759a0ae55f1f42a0de33f0f8742e0902b3c7ee24b64b0c46130881e5b3e620bdc496c9628640f2d9f33c4ee35d1689426e359a0ae55e974ac8626f12591d92c3168a44a1f0e85c220796b3cc6e359a0ae55e9790c4de24b23b258a2d148943e1d0c81e5acf2db8b1c7e3d1185c272d6409dc6cb59a0ae55e974ac862af12491d862d128440f2d67b10aee365acd0572af4bc862af12491d8a2d128640f2d6793dd26a4364b16581b71a3bcd9a4d1184c22f4670ade10a83368ae5c1b7653b641e8eb957ab52b17419d5e2d39d9266a4364b0c5623098465cce6217b0c22059d00d88fe0fbad0572af56c5e2a8578b4c92477fb3876e93521b25862d1585c22099d0bd72e02b9704dcae06b07b725643156c96c922d0f8165c2f6c4a9d40e136bb2ae55ead4ac962f017e9edeaf1719266ac5178240f289b96) (p 221 32 9 0x6738142d723ba4b235280f9d250282cdc0c55e33954aa62b151efb238b0591674b148e2c 0x6b95bacae55e958fa0de25366cf45e190b84c22099d4d1c32a2dae56eb2b957a56428378b64b65366cf45e190b84c22099d4d1c32a31acd0572af89bc67e2b1487c3a190b8263d349711dc6b95bacd0572af89a0de25366cd48a2f1487c3a1709845c32a2fb8cec261103ca8061f7fb8d6572b157a95469590c550af16d98cb659238ac120b9bcd25ccf33bf2ce7e490f8742e070189df0220933cd02df27b799cc3a177a4b045f27b7a9d40f370db7dc6eeb954c85e2d93196caf3f238ac3e1d0b834131e9bcd25ccf0199b1c7a1704cd26c036408b0c2e1104cd26c036208d6682b957c550af19991c86c9628ac32ff0481e612e27acd3e93415cabd2e9590c55e24921b25862d10854220797b3c06c431acd3e93415cabd2b1542bc496499a90d8e2b138642f3e9615dc6b2b957a563f1542bc496499a91d92c3098467d2a6214dc6b34fa4d0572af8aa15e2499a90d8ec51f8ac4e1909cb2545b71acd0572af8fa1506f125cd592c50f87432cf9612d669f49a0ae55e974ac862a85789266a436381c064b59a7d2682b957a5d2b218aa15e2499a90d92c30881c06c42bbadc6b34fa4d0572af4bc862a857892486c9628640ecf0195c4de2df2c92d92c51487c3a079682e6cec1fa0ae552a74ba14c65d2b92ddac9628ac4e1f0e85c261104806ac0507b3a546ec30b8465a059b3103dced396cac25cad396b3826db4ba3ae55ead54a5d2b1338bc5ba632e95caac51f8b452251187c3a130681e5ace3da0ae55ead54a9d2b238bc4cdef16f98cb2d324cd4562703cb416dc6719db68f415cabd5a9791c5e266f78b74bad324cd4520796b38aef5655892d92c596878240f2d9a04)))) (b 380 (b 316 (b 284 (p 253 31 9 0x11dc0e9674c5e531703ed0c6b62c5978bc74b819cfb74c11f7160d338b2fb74bed303e 0x710731084c22019687dfecb845cac54aa34ac5506f131cfc933523b0c5627098465b2a6218d9684b952a8d2b1541bcce6f131cfc9247628ac4e1d0984412017a4a8cf0eb957ab52b1f8aa1506f1739767e4909844132d90015b12a2dc3db6cab957ab6431541c05f6f53cbc5cedb2d964933562b046a2f1589c3e13088265a0b9521e1edb705cabd5a958fc550a837ea04f6f578b6cba5969924132005815b06b87b6d9572af56c862a8380bf5027b7a9d5e2db2d965a6cd269258ac11a8bc56270f82416ce43b6d9708b952a8e2a857a9e4eaf131cfe6a47618ac4e1f0881e5ac431c35b6cb705cabd5b1542a0e02fb7a9e5e2e7669349335628bc421f03cb59c6f86b83f5027b7a9d5a6cd2687c0f2d670ed9687847a9e4eac37f8440f2d17b85df08b954a563e8541bc4c6579f92582350f826ac056715d6ee1775cabd5aa94ac850a8378b9db2632d95ca6cd9fb046a2f1087c132dab0159c7b65b856572af4ac550af124cd48e45618ac4e1104cb5885359a150572af90c5506f16d96cb2499a91c56270f82d9e5365acd0a82b957c7e2a837894ca2cb24cd58a2f1589c3a0903b301ecf33b2d6685415cabd2f218aa0de2d92d94ca2cb24cd58a2f0e8240ecf31acd0972af4ac862a8378b6cb65924cd48ec11a8ac4e1f05b3cb6f765aed6eb2b959abd2b1f8aa0de253669266ac5178ac4619098441207971bd96b759a7d2682b957a563f1541bc4a6cd24cd58a2f1589c320903b3ccef75bacd0972b357a563f1588bc4a6cd24b145e2b1489c3e1d09844120700b84e6f75bb856572b357a563f1587bc4aa5366b145e2b0f8743209038065ee1679be0ecb5bacae55e9590c551a8b81bc5b25b29b34933523b145e210e854220903c119e7b83ae02e0ab7595cabd2e9590c55e2d92d94d9a49238bc5a0796cbd9e5b658abc48ec57f81e5aec13c0dc282b957ab53b1542a0de25f2b94ca2cb24915da2f168742e0d04c380a6f80b850572a953a7d2f1542bc4c6612e95c924722bb4562704d580a0f33addc282b957ab552a74bc550af131974ae53669248aed178ac4e09875580a6f70a0ae55ead8ac3de2552491c8aed1589c1243390f8742e070186) (p 284 32 9 0x672cdae3547a190cce16382091674bc846f28b11e2d166bba62c488f8f858fb790d5c02c 0x375add669f49a0ae55e9591c7e2af129b34922f158a44e190496dd6b34fa4d0572af4bc862a857892486c962bfc0f3827bad6eb34fa4ae55e9591c862af16c96ca6cd248bc562913864125f8e0881cce030bacd0572af8aa15e24923bb456190b8265c3f8da7d2682b957c550a6f78b8c9335768ed6682b957a15da2b1387c3a190b826683b8d5cabd2b1341bc5d24b9ab1c7e2b1187c3a170981e5aec6416e315a552284ae54aa34ac5506f13192c93352390d8e3f1589c46170981e5aec6418d9572a953a5d2b1542bc4c65d2b94ca2cb24cd48ec317874220d96d5998ec621cd9572af56a5647218abc5cedb2d965a2cb24cd58a2f1589c421d04cb416e2663859c7b69a12564b177e9ede67378b4ca65165cd45e2b1387c3a0700be9e93e33b2dc172af56a564b1780bede2e7659266ac5178ac4e210e84c220903b30d64f158b03d8ec35da6d26a2b957ab63f198ac3612f173b7cb2499a8965b2005cde546b65b0d76a74fa4d0572af56c6e2b0d78b9ca651659266ac5178b44a210e8265b1c8b1ec661a25903859d2a0fb2ae55ead4ac8e431586bc5ced92db44a651659266ac5178ac52210e8265acc70b38f6b7855caa54e974ac5506f131974ae53669248ec11a8bc56270f84c2209ab0159d2a3db2e1172af56a562a8378b9c933523b0c5627098440f2d674a9885eb952a8d2b1f8aa1506f16d98cba5924cd4562709846400b6c4f99d2a33b2ae55ead4ac862a8380bede2e76d96cb2499a91d8a2f1589c261103cb416d89f4a8f7f605efcf4f35373846d35bbbe1172af56aa52b258fc55e2e73195ca6cd9a8bc56270f874261106826acce951fd3e93258589e181b8ab80ac4a1369add5572af56a564b218abc5ced92d94d9a2f0f87426110481ccee1674a8df136db861172af56a563f198ac35e2e76f96493351589e5b208b02d9d2a3586b9dc72d9785e26db5b5cabd5b2390c561af173b64b653669245e0996cbdc2ce9518c8e16ce9504)) (b 348 (p 316 32 9 0x432a8e83e11b39d2e9823a5aee01a8f9ae8f23c7dc02c703edd2c5238b1d27d163a5f6c5 0x74b75b6d1e4b1780bede2e32a9245f9d1dd2dd6db4192c5e02fd3dbd5e2e32ab44922fce80c9748b957ab64b1778994c64914ca0669f497195650cf0d93c8e500f4fa6d2682b957ab6431583a14e2f16d96cb2499a8ac4e0b0196e8b1b75a7d369347a0ae55f1f8ac1d0a737895d96499a8ac4e1d664b0cf4775b6d3682b95babd5b15839d5e2592ab44a651659266a2f0eb301e676da7d369347a0ae55ead4bc862b0742bc5b65b2c9559a4d24cd456270f82c06738db6d3e93475cabd2b238aa14def124cd486c9618ac4e116700dd8c433bad6e9f495cabd5a9591c7e2a6f78954a6cd24cd45e2b1489c325f75add0572af56a5e47218a9bde2e36c96caa53669266abf1787580632984b4c53060b669357f9d01b00374775b6d368ab95babd5b1583a3de2592a9266a3b608bc339d0197e8a431539b64b65721b258a2b1387c3b2c1fd05b68e9534856561f75a9ae56eaf56a5d2b298aa35170378b64b6d32490d92c5158a44e1d0a846099c95cb0febd5ba9ae56eaf56a5d2b218aa35e2d92d94d9a499a8bc5a29ce4bcc73d5156954271f55a2ae55ead4ac8e431784bc5b25b6992476c1178a4461304c18c73775c1ae56eaf4ac862f1583a3d1a8b81bc5b25b699245a1d0a826092f959be5eeb83af56d72af56a56431546bc5b25b2a94d9a499a8bc5a1904cbccf3782a2ae56eaf4ba56430747bc5b25b248ed822f16e725e579aa6ad55b178ac1c3f315156b4c272d75aed6d72af56a5d2b2390c55e2d92d954a6cd24cd45e2d148665e6794b6e4d2a813f9ecee551681e5f2c1bc9640562709bad669f49a0ae55f1f8aa0de25328b2c9335178ac4e1d03b301ecf9619dd6b34fa4d0572af90c5506f16c96ca651659266a2f1589c3a076603d9f2c37c6dd29f495cabd2b1542bc4933521b25862b1384c232a7615) (p 348 32 9 0x23b5c8eaa70410c48650c7c7cf250ba50cf2869418b285e18a50bc62c11666b62b5c46ce 0x1c888c261103cdc061fa5b6d3e93474ac962e7578b8cab3b24cd486c9618ac4e1104b10bdf27b7a9d7380f9607dd682b957ab64b1780bf4f6f53abc5c64917ca1f04b75b6d1d72af56a564b1780becdef1719559649178b43b9c664be58636da7d268eb957ab52b2590c5cdef171b6cb6592ab349a499a8ac4e1f05e700673c7cb12d92c519aec3a07ce0ae9e06fd3dbd4ead3669342b047d672563bc3d9e9d6ead92a35170319af456270e844120523e4e8f2f75adae55ead4ac96431746a2e067578b64b6592a94d9a499a8bc461d09824067fc8d0e5c239c3386f1b67a3cb56f8ab957a5643178aa34eaf16c96cb25366934922f0f814066bc6dfe8f4fc45cabd5a9592c5ceaf12c924120323e168f2d6d5cad55e9590c5e2b017dbc5b25b2c92486c9628bc5b9c9799f013b258ba2e06752f964921f0acac063bbedde872d755cabd5b278ba35170378b8da649168742a1194670cf2f959aef767a7adee572b157ab5469592c862e8d78b64b65729b349a2f1589c3e090280cef79bacb2cd425924e70476fb3cb5b771b5a3ae56ab357aad2b258ba35e255248ac4e57b6d1e9f4375daae56aaf56c862e8d45c0ceaf16c96cb2d324cd456270e854239c33cac0683b3cb56f63b45cadd5e9592c862e8d78b64b653669245e53b2d3a2e06cd26cd42209018ae8f4fa1baec35eb95aabd5b218ba3517033abc5b25b2cb4c93351589c3a1508e70cf2b01a0db6b7add751d72b757c96431778b64b65529b34922f0494e9ebd5b5cabd5a9592c862e8d78b8db25b29b34933517ca0af57a3d3dd69faca4ab64f218ba3517033abc5b25b2cb4c93350e854239c9580ce7575eadeb15b2790c5d1af171b64b653669266a2f9413eab4f4fa4ae55e9592c5de24917b6d6e9f49a3ae55ead92c7e2e6f78b8caa53669266a2f9415ea6b6b957ab64b218b9bde2e36c96caa53669266a2f16ca3392f2fd46992a0fa5bad3e93424ac962efd3dbcce6f171cec922b13875f4f49616))) (b 443 (b 411 (p 380 31 9 0x3c99ce9703a5ae6b7da3e510d6bb8250b37dc363eaa86ba5789874af1aef2703387cce 0xe8b1b4fa4d1d72af4ac8e3f15429cde2579990d92c5158a44e0903b3a586ba3b6d6d72af56c8e2af12c94d9b3321b258a2f1486413240196d669f49a0ae55e9791c862af16d96cb33321b258a2b1489c0e0b9800ccf476dadd669f495cabe471578964a6cb9990d92c5178a43a0f984b0c74559a7d2572af4ac8e3f15429cde2579990d92c5158a44e1904cc25867a3b6d6eb34fa4ae55f1541bc4b25366ccc86c9628bc32096780cbe9f49408c456277f81e000f018be8ab34fa4d1b26b957a564b1f39bc4ae4b99b258a2b1384c2209694c19f2a37c6d3e93935cabd2b258abc4aa49768266e3f6da7d2727415cabd5b2590c5602fd3dbd5e2db2d964aad19990d92c5178ac4e090382e60836da7d2727415cabd5b258fc5602fd3dbd5e25568ccc86c9628cd762f0e8240f303bcae369f49c9ae55f258abf5e67378ccc86c9628ac4e1d04bd2585f95c6d3e93935cabe4b1f8abf5eaf12accc86c9628cd7a2d04cbc06636da0ae55ead92c862b017e9edeaf16c96caad129945973321b258a2f1589c3a0903b3260838da7d2727415cabe4b1578954924364b15fe07983b09ee159a7d2726b957a564b1581bc4aacb9990d92c5108742a098233260cf961bd669f49a0ae55f2590c55e2d92d954a65165ccc86c9628bc56270e8240ecc07b3cef2b4fa4e4d72af56a564b218abf5eaf16d96cb25566936664364b1456270f8241730019fe36bd4fa4e4e82b957c7e2a8d78ccc86c962cc2584b95ade4e82b957ab64b218abf5eaf16c96caa5366ccc86c9628bc5a1904cc25e033bd0df572af56a564b1580bede2559990d92c5178ac4e230c84c12079619e871b7da7d2726b957c962af12a92486c96182660036214e4e06897e9edea7569b349a2d0abea5f2b0190e369f49c9d0572af4ac962af12ab349a4921b258a2d0fbfc133097b38ceb34fa4e4d72af4ac963f1578954964964b0c220998310a6b34fa4d0572af4bc96431578b6cb6592a92456270382e60cf0197e8ab34fa4d1f26b957a564b1f8a9cde2572a92486c9628ac4e190481e586ba3b6d6eb34fa4ae55f258abc4b25529b34924364b145e1904b3c066391acd3e93415cabe4b1578ccc86c9628ac4e190481da5306796e45fa7d69be8061b415cabd5b258ac05f67178ccc86c9628bc56270c8266d300196) (p 411 32 9 0x943ed1e8f4c53208bc3a41262628fbca51438235e0886988d5af1f554ea62bc59a85f6e0 0x1e5dfeeeb958abd5aa94ac962e837898caecd269248ec71f8ac461f0b84c1a099733806c841e7dfee9775cac552a192c5d0af13195da64761bfc2a0d04cde69329580d886fcee6d05469592c5de2592491c1a09ab80c7f995b5ca95471742bc4c6d329b34922f670ff2ab72742b4ca6cd9f90c822f168940ae16710dfeb6b958abd5aa953a5d2b178aa0de2632e95da6536693486c71f8bc56230f85c2609ab4b99c036424e42dab957ab64b1780bf4f6f53abc5a6cd2690d92c5178b44a1f04be9c2ce019ce2eeb5d5ca95469592c5d07017dbc4c73f248bc5a057094dc6b94280bec5e230f84c2332708ce86ff7dba2e562a953a5e4b1742bc4c65d2bb4c8ec37f826ad379a4c99c03621cdb6b7475cabd5aa953a5e4b17419d5e2632e95da65366925862f158441a099f4ca5cce01b110e86cd26b147e237f84d9c0315b6d6d72af56c962f017e9edea7578b6cb2d329b349335178ac0efa05b627d3297338067fc1a3ae54aa34fa564b1746c05f6f16d98cc2499a8bc3a0b6c4fa64e1961af06dd475ca95469f4ac963f1746bd4f2f131984ae499ab147e2d1187c3a1304cfa5cce9620f06df5ba3ae55ead4fc9e2e8d45c0e02fb78984aed329b349335178ac4a1d0a836af3e99386560347b6d6e8eb957ab64b1741bc5a65366ccc86c71f8bc56230b84c133e984b99cc839d0df6f36da3ae55ead8ba1506f169ccc86c96185c220935cc19c5f8dbcd6d72af4ac962e8378954a6cd9990d8ec51f8bc4613039ae7d306700d90735b4094d9ac51f88dfe1303c027cce018edb6b6b957ab64b1780bf4f6f53abc5b6596994d9b3321b258a2f1581df40b6c4fa612e6700d0e52d314b859c178d5cabd2b1582a0e02fb789266a2f16894461f09826053270b38beeeb957ab552958ba35170380bede2632bb4c9335178b44a1d0a84413569f4c9c32b671fe36db475cabe2a8380bede33321b258a2f04b86584b8dbcdb6b777a0ae55ea98aa0dea757898cae536693486c7628fc5e230f84c1a09791ad9c036422d6eef415caa62a8541c05fa7b7a9d5e2632bb4ca6cd2690d92c5178b44a1f06825e4e16700d0f1b4fa4d0572af8aa15e24921b1c7e2b1388c2e1398320a71b4fa4e4d72af4ac550af12490d92c30882660036213e369f49c9d0572af8aa15e24921b258aff984b08e9f49a0ae55ead4bc8e4315429bde2db2d964ab3321b258a2b1381e480b981be8edab957ab6471578964a65165ccc86c9628bc521d923301f309618)) (b 475 (p 443 32 9 0x62c359cbc18188d7288f8f8b2741f2f1d2fb704a1d2862cacdf6e9552cd9ce07047d9d1f 0x71b7faed0572b157a95471541bc4c64715bfc13379a4ca5c577faed6682b958abd4aa390c5506f16d98cb6599991c86c9628ac120b07cb99f2c3bacd0572af90c5506f16c96e7f332390d92c5158241f2e67cb0b6eb6facae55e9390c5506f16c96e7e4715874120f9733ca7270ffc47182fa77e59cf496c704cea692c15e9dfae8b39e92d92c57f826582fd3b6d1d72b157ab552a74ba564b1741bc4c65d2bb2e764923b1c561d0b8341207664c25c83a1bede572a953a5e4b1742bc4c65d2bb4d973b259248ec920b0c3aff069ad99329800cfe76c920b15fe070de9df9664b99b258a07018994ca2cb178b44a1d0b81e7d36708cf49664b21cb0061b7ea0ae566af56a564b1742bc5a64b24cd48e4363b3a5853d1c5dd6ba9592c5e068980bede25328b2c922f168742acc9f386572c33bfde682b958abd5aa551c962e857898da6cb2491c86c70e85c126b6633a586f7fba2e562a953a5d2b258ba15e2632e95da6477f826ad379a4c99c63d1bfd4282b958aa54e9792c5d0b017dbc4c65d2bb4d964364b145e1d04d59993207b8658837fba5a282b958aa54e9792c5d06f131974ae477f826ad379a4c99c0333e8dd683258bbc5a24917e766ce16700c77a1505cabd5b1741bc4922775a0ae55ead92c5e02fd3dbd4eaf1699245ef870b389eff79a0ae562af56a9547178aa1506f131b4da33321b258a2f7f824d6ce961bdfee968a8d0572b154a9d2f258ba0de2632e95c8eff04d5a6f349900ccf3f75ccd0572af92c5e02fd3dbd4eaf1689245ee125cfdb68eb957c962e8380bede24921b258a2f04b86584f8db6d0572af92c5e02fd3dbd5e2d19990d92c5178240f307096e2ebab957ab52b258ba0df6f739bc4924721b1c5a097e3d260ce0198d1d72af56a564b1741bcce6f12491c86c9628ac3a0903bd25cce9618dfe82b958a95471741bc5b6632cb4d9a4d2490d8e3f1588c3e1709826aed89733806c83fd0dfefb745cac54aa38ba1506f131b4d861504cd2652b01b10b6feb958a9546958ba0de2db31965a6cd2690d8ec51f8ac461f0983413576c4b99c03641f) (p 475 32 9 0x791887cce6723d3128703ecb27d553a5e48f50a1942fb820d58ae0433edd2f2793c98ae9 0x1ebf56e6b957ab532958bc4d06f17592c8ac7158a44e1f0e85c120700bb0d7ac6d25b1c7e230b84e5ac815ea26e264714c5037136daeae54aa34ac7d06f13192e6ac96187c3a150882402cf2dae56684b957a563e837892e6ac9618ac4e230f84c220967b10b6b91f88bc496c7158a44e130881e5acf760fd723f0f7895496c71589c46130881e5acf7610e2f136dacae55ea953a5d2b2189a0de2632e95c973523b2482c3168a43e1d0a8340f2d67a0e26db59a12e55f1f46a2e06f125b258a2b1387c3a150882403046798e371759a2ae55e974ac8626837892e6ac9628ed822f168a4461f0e84c220737a140d96210a80608cc6789d9ee10336b2482c5108742a018233c6ebd59a0ae55f1f46bc4973564b143e1d03cb67cec25af56682b957a5e431346bc4a6516592e6ac9628bc521f0e8240ecc7619e3717455cabd2e9590c4de2cd2692d92c51db045e2d1487c3a0796ce9d86b8db8d0572af429bdc6ed1687c3a1704cbc7f1b415cabd0aed1588c3e1d0b84c22090283e5c478db850572af42bb456270f8742e09028ef4f1b5d5cac55e958aa0de24923b1c13379f4c08fa7595cac55e958aa0de25328b2d92c5178b44a1f0e8240ecc9bcfa60e1679bf4f1b5b5cac55e958aa0de253669248e45638fc5e2b0b84c0f3e984ba5403641ccf5fe099a4c82f1b8baeae55e958aa0de24923b2482c316885fe1504cca6057d3c6df972b357a562a837892e664764b0c5617098440f30974a806638baeb2d9241618b4421d0ab319f2c620ef4eb2b958abd2b1541bc4a65165cd592c5178b44a1f0e81d99379f3859f2c37aed6eb2b957a563f1541bc4a6cd25ccc86c9628bc261104cc1c32c9519d6eb2b957a56431541bc5b25b29b36664721b258a2f1586413309733e586b7eadd6682b959abd2b1542bc4a6cd24cd48e4364b0c5e2b0c8465c03621ad76b7595cabd2b1f8aa0de2536692c933564b145e1f0e84c220970cb2546b8dbfd7572b157a9546958aa0de2632390d8e2b04cde692e2bc6dfd72b157a9546958aa0de2632390d92c31584c2209974a806ec6219))))) (b 760 (b 633 (b 570 (b 538 (p 507 31 9 0x381e4627dbc9d2aa7011e2ce97db15c0f21aca22d5574b39f6f28fba5c0237933a2d04 0x1acae55e958fc4d0a837892e6ac9618ac52270f8742e1308e76592a31acae55e958fc4d06f339bc4973564b0c56291387c3a1308bd3393e964a8d606f53c9d4421508c119e0315c6db6bd595cabd2b1f46c150ef53cbc4973564b0c5a1f0e84f392f953b1886f59a7d2572af4ba5643137892d92c3168a4421f0e85422079c4bd9e03621ad6684b957a563e8d45c0de24b9ab258a2b138843e1d0a844130467cb0cebd59a0ae55f1f89a350af125cd592c51487c3b2c25add669f495cabd2e9590c4de2536692d92c5178b4521f0e81e5e03316d9667a0b6c4fa741f8daeae55ea953a5d2b1341bc4c65d2b92c8ac9618ac521f0e84c220d0481e5d2c951ee36bb595cabd2b1341bc4a6516592d92c5178a43e1d0481d993770cb0ceb7595cabd2b1341bc4a6cd25b258a3f178ac521f0e864260903b865d2c951be3572af4ac4d0af125cd592c3158a43e1d098467d2e964a8af1b5dacae55e9589a0de25328b2c973564b145e290f875993770cb0c6b7595cabd2b1341bc4a6cd25cd592c5178ac521f0e864133e70cb99f2c3589bc67e297605e87217dc9ae55ead54a9d2f1989a15e2632e95da6cb25b2586290f8742a0d04b32692b6220e86fab957ab52b2589bc4aa5328b2d9241628bc5a291288c3e1d098240ecc70cb1d87ba1bed6e8eb957ab552a74bc4d06757898cba572a94d9a4b64b0c5e2b1488c3e1d098441a09944d1c32e4bb6d6e8eb957ab6268378954a6cd25b258a3f1788c3e1d0982650e19619e3572af4ac4d0af125cd58e3f158a4461f0e85c272e963b1905b79b6d1d72af56a5e4f1989bc4973523b2586290f8742a11941ae572c76310dedb47a0ae55ead93c4d0af12a94ca2cb25cd592c5178a43e1d6638658ec35b6d6e8eb957ab52e958cc4d06f12a94d9a4b9ab258a3f178b452251187c3a1394386587f89b6d0972af56a5e331341bc5a64b9ab2586290f8742a0700b3a54c4335cabd5a974ac66268378b7cb2d39ab258a290f8740f2d05b39d8c63192c5e280f5d5caa54e958fc45e2eb31974ae4b9ab1c521f0e85c1a099055a7d2b679ad6572af4ba56431388bc4973523b1c521f0e85c0f2d95b3dd85ab954a9d2e958cc4e1ef131974ae4b9a9158e3f158a44e230f8742e130681e5aec641ee26dab954a9d2e9589a0de2632e95c973522b1c56291387c3a170681e5b2a761c) (p 538 32 9 0x74c11aee07947e62e9943c8a0fb74b5dc0fb86b5e2cf21f47e62e98b188b286794116647 0x1c6e4d72af54a9d2e9591c4de2632e95c96c71487c3a170682670ce9619e369f49c9ae55ea953a5d2b2589bc4c65d2b95496c71487c3a170682670ce961ce871b7dc9ae55f1342bc4973364b0c56291388c261104cc258fe2fd0e36fb425cabe270342bc666335e8ac52271184c2209824c19cba31d0e36fb425cabd2b1346a2e06f199b147e335d8ac52271184c1207983f8d6bd4fa4d0572af56a5e431346c150ef12a94ca2cb25ccd92c5178a4461d098240ecc981fd7ab74fa4ae55ead4ba56431346c150ef12a94d9a4d25ccd92c5178b452230f84c0f309780d0ebd415cabd5b1f46c150ef12a92e66c9628ac4e230f84c120707cc1fc67dbece86fb475caa54e9789bcde2632e95d9241618b452230f875fe1306825e93497b3a5883dbc9ae552a74ba5626857898cba5725cd58e291187c3a17098367cce961a92d8e3d0bcfa6c036408f4edb475cac55ead91c5d0a6f78b4c933564b0c562913854233e95b3806c437ecdb68eb957ab52f1989a15e2d325cd592c31487c3a159f4ad9d2c6219e36db47a12e55f13429bde33519af456291388c3e1d098473ace2fc6db68f425cabd2b1341bc66ac51f8cd762b1489c461f0e84f3b2c31c6d1e84b957a56268d45c0de6737892e6ac9628ac52270f8742a097a4ae586fd3d0ae562af56c8e2f1346a2e066f78b8da73564b143e1d0a846099c33cad9d2c3bc6db68f935cabe268d45c0cdef19a8cd7a2d0f874239c97b39745f6da12e55ead4ba56331346a2e06f53c9bde335628fc66bb158a44e230f874279c671ed0572af56a5e331346a2e066f78cd466bd1687c3a1508c13393e9b4be566b4219aef393e9b06d7a9f49a0ae55ead4bc86268d82a1de25529945964b9ab258a2f1488c3e1d09e71992c3faf56e9f495cabd5a974ac86268d82a1de25529b349a4b9ab258a2f168a4461f0e84f392f9621d7a85415cabd5b1f46c150ef12a92e6ac9628ac4e230f874279c07cb0cfb6b954a9d2e958fa15e6737898cba5764b1d862d0f875fe1306825e93497b3e592a3ded7650a83208ac4e210a80c57b04b208ac4e210a844062743c9bd4f27564905862d10bfc2b2f018ed6572af4ac4d1a8b81bcce6f125ccd92c51f8ac52270e84413047a4c2586b5eacd3e93415cabd2e9590c4d1af129945964b99b258a2f168a43a07984bc06735eacd0572af8fa35e24b99b258a2b138641207983f89c96c962bfc0f3e0187)) (b 601 (p 570 31 9 0x1408e50310f8c41a0d08c586b431ace8473a044461808b5de4627031608f2312a966bc 0x190c55e33564bfe5d2a1190c55e2db9acb99e1f1578cd592ff8e4ba54231b8abc66ac962bfe392e950ac55e335974a9901b218ec55e2d99ab25ff2e950ad5e5a0af9ab82be5eb570764b15ff570990c762af16ccd592ffab4ba542f218ec55e2d968cd592c57fd5a5cce950ec863b1578b666ac97fd5a5ccf17a5c863b1578b666ac962bfead2e1990c55e3356e4b99e1f4b8ec55e2d99ab258affab4ba58333103a7d420c0fbdb00b4003c6d7572af4ac4d06f125b1c7e2b1487c3a1709826712e964a9905f8daeae55ea953a5d2b2789a0de2632e95c96c71487c3a17068265138961adc676c71f88c2e130380d902ba1c6df572af56a564f1342bc67a4b638ac522309826513470cba586359a7d2572af4ba56431378cec96c71487c3a1704c7a712c2beeae552a74ba563e837898cba5725b1c7e2b1387c3a1709834133867cb254c839c6f7172af4ba563e8378b54ba5722b1c7e2d0b84c1ad69e4d25f2a01b20d7b8d72bcec3e1d0b836780315ede3726b957a56268578cf496c71484c1334964a897b78dc9ae55e9589bc49735638a43e1d0b84e7d2c9513f6eb2b957a563e8541bc4973364b0c26110481d9f2c9514) (p 601 32 8 0x117d353535626262231174626262236b86987d8674a1238662861a74622c5950 0x6d8072390c55e2d966cd592c596cba54fe1bb74862ad99705dd26ac962cb02ee34766bd19c17478bc55e2d39ab265cce620ac5e2af169cd592c39d339882b178abc5a73564b0dff3a670ad72e12e07ad01d964b1780bf5eaf171cd58b289b8cda64b1780bf5eaf169cddc22b69b2c962af168b165b229b0ad964b1578b8da2c596c8a6c2b427a4e81e47218ec55e2d39ab265d2a7f0bc8e431d8abc5b2d368cd592c596cba543b4d91c862f1578b65a6d165cd592c596b325c434d90c5e2b0778b65973564b15992e1ba6c8e431578b65a2cd9ab258b2d974a876c761af56e431578b659b3564b1466c34da2c8e431578b65a33564b15832d9b4ba5446cd96b001ec34da2c862b0778b666ac962b066d2e1d91c862af16ccd5932e67bf856bb5bacc8e431578b666ac962cfa5ccf1dafc1416b32390c55e2d99ab258acc9f4b866bd5dadd66431578b659b3515ae4b99efe0991c862af16dcd65d2a7f09d6647218abc5b33f9708))) (b 696 (b 664 (p 633 31 7 0x18b5f4a069f238f6711ab38ba6bd6d68236b41f3e6af8d3eb28e859 0x371ae566431578cd59f2c950adc6b34fa4c862af19ab259f2c17b8d669f4990c55e33564b159f2c19ae4862af19acb99f2a11b8cb415dac962d599d2a0d96cd9880f4789bc5bac596b383e8f238bc4de2d39acb59c274791c5e26f16eb4e6b2d670acb6680b71b2c55e2d162cb59d2a13b8d96471578b458b2d674a856e365a6c8e2b0778b458b2d674a866e36591c5626f166b165ace950bdc6cb4d90c560ef168b165b2a17b8b265b566785d659aed64b15dd567088dc598cf079fbb65b566205d6636cd76b258b567088c759aed77559c21b71acbc67f2d6786dc5932d9f33c2ee2c962cb67ccf0db8d7416e35990bc65acf0db8d66431378b258b2d6789dc65ac807b8d96b3218abc65acf11b8d96b3218abc58b2d6789) (p 664 32 7 0xd7afef4c5d3a7dd78a3b57d1da91c5ae86247891a3d71d1d0b3af159 0xd96b3428fc55e2cb9ab1598cf17b2d6685218abc5b2cb9ab159e2f7bb2dc2b3428abc59b3564b165acf1bbdd96e159a147e2af166cd58acf19b2d663f1578b366ac57033c56f770acd0a3f1578b358b2f70b3c66f770acc7e2b0f78b358b2f70b3c66cb70acc862af16cb366ac962cb59e3783b2d66431578b659b3562b3c5f055990c55e2d966cb65ecf15b2c55e2c57fcb5d81f708abc5db560bc05c22af176d5836e11578b35db0eab07dc22b0f78bb42e72075cacbc5b2cd9ecea68e1950ad72b32178b659b3d9d4d1c32a17b8d65e33f9bcd25ccf11b8d72b2f166cd5c2cf964a856e33b9503dc6b3218abc67f379a4b99e2af99bcb01df2f59b83dc6431578b667f1e9bcd25ccf17acc55e2ff9a4da5c1f349b3101eb31578ccd92c57fcb846e35cacc55e33567cb2542771acc7e2af19ab25873e953105ee3598fc55e33562b3e592a15b8d663ef19ab258acf9609)) (b 728 (p 696 32 8 0x747dbce0aa98a1b3c58686bc987474a198869862aa8f8f86598650506b74596b 0x1b2dc24b1780bede2e765cd58acc19b4d964b1780bf5eaf169cd58b289b8dd96e14791c55e2e76cb4da2cb9ab258b2d6633a54ec7f14d96c35da7d36932390c561af173b65a6d165cd592c596b325d2a7f18d968f238ac35e2e76cb4da2cb9ab165acc70b3a544b6591c862b0d78b9db2d165cd58b2d663859c4365b85568f1578b9da6d166cd5932dab33a54ec23b2dc2ab47c2455e2e769b459b3564b065b56674a9d84f65b85568f848abc5ced368b366ac962b065b569f33a54ec2bb2c862b017dbc5cedb9ab165ad89f4a876cb708ac05faf16db4d9ac560cb5b0ce1db2dc2ab47c2455e2e76cb4da2cd9ab258b2dab33a54fe29b4d564b218abc5ced966cd592c596cdd9d2a2190c55e2d966cd592c596cde5d2a19b4d564b218abc5ced966b859d2a19b851f09238abc5ced969b366ac962cb59d2a7f11e2647218ac35e2e76cb366ac962cb59d2a7f10e2647218ac35e2e76cb365b2f70b3a543b65b86122af173b4d9b3f9ab065b56674a9d843658abcde33f62cb5e92a760ad96e1848abd5e2e76db4d9b3f9ab065ad8674a9d84b87b2c862b017dbd5e2e76dcd58ac196ca87ecb708ac05faf578b6da6cd62b065ad8670fe1ecb218ac05faf578b6da6cd62b059c3b65c2455eaf19fcd65ac413c3596e11580bedeaf173b366ac596b38770d707ebd5a6cd96b3846cb848abd5e2ff96bb046e18478b9db2cd9fb065b56670bdc2ef2178b9db2cd9fb065b56670cd96e11578cd5932d67bb04ecb70acc55e33564b165acf760b) (p 728 32 8 0xaa8f234762bc62aaa16b626b1a6b74747d86747d62232c353523114759a1a1aa 0x38fbad569b2390c55e2e36cb4d9b3564b165f2b9612e8f1f75aad368b2390c55e2d969b366b9d1f66e75800fa290c55b2c962cb03f4775a6d162b0778cd5839d15c7dd6ab4da2c8e431578b65a6cd9ab258ac1ce4be572c29af54e431578b659b35ce4bc571f75aad368b2390c5e2af16cb4d9b3560e725f2b25bad368b2390c5e2b0778b65a6cd9ab07392f9591e5eeb83af4862af16cb366b2f17cde0a8b2183bc5b2c1ce4bc572d75aec8e431578b659b35978be4b200b4fa4c8e2af19ab265ecf963b05eb34fa4c55e2cb9ab258acc67cb066eb59a7d263f1578b2e6acc67cb066eb59a7d26431578b6597356633e583759a7d26471578b366ac997b3e592a760ed669f4991c55e2cd9ab258acf960cdd6b34fa4c8e431578b366ac962b3c6eeb59a7d2647218abc5b2cd158abc65a0f598abc5da131578cd5dae00baac55e3359685d65db3407c601dc2ab1578cd65b560fb85562af19ab265b567609d96e1478abc5ced368b2e6ac962cb598ce953b08ecb2390c561af173b6da2cb9ab165acc674a9fc4765b850a2b0178b9da6d165cd58b2d913319d2a7612)))) (b 887 (b 823 (b 791 (p 760 31 8 0xe9593e357d7d50868f62598f628f596bb3746b7486626b3574bc8662bc6ba1 0x1d0dd69f49a3c9e4b218bc5602f171b65a6cd9ab258b28ce4be56ce9619e9e06d366c11f59c95b384f87b3d3c9606bd0dd969e06cd9a85e8f4397bac96431781bc5b2cd9ae706f8dbfd9e8f4f9692c862f1578b659a37c6dfe8f4fc492c5de223c2d1e5a43178ac05f6f16cb258b9c978eefb77a1cb5d64f1781bc5c6d3946725f2b1fdeecf4fb992c862ef16cb34576fb3cb6e36b4792c5de227b6d1e9f4375dac862f0378b65a735ce4ac7f6796d8ed24b218bbc5b2cd15d1e9f4375d86be431781bc5b2d39ae72563fadd751e4b218bbc5b2cd13d3d7a4b218bbc5c6d966cd6502fa3d3dd69faca4c9e4b218bbc5c6d969b366b28ce4ac9f575ed649e431778b8db2cd9aca0669f49a3c963f1778b8d9b35940bea64b218bbc5c6d966cd6519c978cdd69f49a3d0a4b1780bc5c6d1ceca2583ba5bad1e4b1780bede2e3ce8ae96eb258bc05faf578b8da39d17a7d25c7286785d569f4991c55e2e39ab265f2c760ce3eeb55a7d36934791c560ef171b4da33564b165f2b9614e8aeb4fa6d268f1f8ac1de2cb9ab32583ba3bad362b0778b459735660ae3eeb55a7d36934791c560ef171b4d9b3564b165f2b9614d3e934791c55e33564b39d8c417c7d569f4991c55e2e36cb4d9b3564b165f2b9611) (p 791 32 8 0xaa7db3867d8f6b9886986b866b625074747d7d6b592c591a6286ce6b35627dd7 0xe569f49c9c962b017ebd5e2d968b2e66c962b325e4b95a7d2727258abf5e33364b15e92c1bcad3e939392c5602fd7abc5b2d165ccd92c55eb325e4f2590c5602fd7abc5b2d165ccd92c5660ed3e939392c55e2cb64b32692f67cb06ee159a7d2727258abc5973364b1598cf960fd669f49c9c962af164cbd9ec417b85669f49c9c962af16cb2e66c962b319f2c21acd3e932590c55e2d965ccd92c56633c772b7da7d268f9392c5602f169b35933497cb086bd4fa4e4e3f1578ccd92c5960be57272590c55faf578b659b3364b165e3ba1bec962b017dbc666c962cb05f437da7d2727258abc592c415c9c0da6cd7d4be56ce11a7d2727258abc59ac962bfe5ece19a7d268f9392c55e2cd64cbd9f2c19acd3e9347c9c962af166b258acf960de8ab34fa4d1f27258fc55e2c962cb06f4759a7d264b1578b3592c5678be469f4992c5602f164cd04f22fd69be8264b1580bede33364b166c27919b82d3e931578b8e6ac997b82582ba5a7d268f258bc55e2e369cd592ce620ee97434fa4d1e4f258bc5602f171b4da33564b16512f95b3a585b7592c5e02fd7abc5c728ce4b05f49258bbc650177592c5e02fd7abc5c7287c0add68f258bc05f6f171b2f38cc97cb06f4375a7d268f2792c5e2b0178b8da6cd9ab258b28ce4be56ce9617)) (b 855 (p 823 32 8 0x98c5a1987d9835aa2c598662747d2c626262597d596274746b236b74a186aa8f 0xd1e4b178ac05f6f16dcd5b13e9938656ce9610de68f2792c5e2b017abc5b2d366cd58b3e993865d2b674b0af836fa3c9e2f0380bede2d366cd6af3e993865647a1bcd1e4b178abd5e2d366cce7ce19733a5843a1bcd1e2f1578b4e66c961cb99cc41bbcd1e4b178abd5e2d366ccd8b3e70cb99d2c2166b16013e6705de68f258bc5602f578b4d9b3364b167ce19733a584b2969b859c131580bede335814c9c2ce13bbc5e07017dbc5a735ab4fa64e195b38768f1580bede33364b15c32c15bcdde2b017ebd5e2d366b15c2ce19bbc5602fd7abc5a6cd64b15e4e1670dc55e2e09604d3e931580bc5c6c997b82582b4fa4c8e2af164b164934960ad3e93238abc666c962c92582ba391c55e33364b16492c13d153e934791c55e2d999b258ace960de8e471578b3666c962c904e9f4991c55e33364b159f2c15d1d669f4991c55e33364b159f2c19d15669f4991c55e2d999b258b2c19d1d669f498abc59b3364b159e2f4fa4c001efb4fa4c962b0178b26692f960bd3e939392c55e2c9664d25ecf960cd669f49c9c962af16cb3666c962b4a5ecf964a88f2b7da7d2727258ac05e2d364cd25f2c1dd0e56fb4fa4e4e4b1580bc5a2cb99b258acc97cb0969f49c9c96431580bf5eaf16db4666c9628f) (p 855 32 8 0xb3bca17d98a19862aa6b6b7d866b8f986b9886aabcbc98a1aaaa8f3e8fa1aabc 0xe86ff79a3c962f1578b4da2cb9fb2598e1974ad9d2c27bfd1e4b178ac05eaf169b45973f64b15993270cb99d2c29e8dfe4b1780bf5eaf169b4592c5ab4c9c2ce9611f46eb258bc05faf578b4da2e1674b06eff51a3c962f017abc5a6d164b16ad3270cb0868f258bc5602f578b4e7ec962d5e64e19733a58477fbcd1e4b178abc5a6d199b258ae19733a58434792c5de2c962bd25cce960ae7eff99a8c962f017ebd5e2d368b258b5699386584b9fbae664b1780bf5eaf168b845f3f4792c5e02fb78b258ae1960be86ff79a3c5e2af169b265d2b673106e8f258bc5602f168ccd92c570cb99d2c1d92c5e02fd7abc5a33364b15c22fa1bcd1e4f258bc55e2d366b865d2b674b07f4379a3c962f1579bc5a6cd64bd25d2b674b0868f258bbcde2c962bd25cce960be86f34793c962f157abc5a6cd70cba56ce9610e86ff79a3c5e2af169b25872e95b39883b7fa3c962f157abc5b6d366cfd8b576c3865cce9612e86ff79bbd1e4f258bc55eaf169b367f5770cba56ce9614e86ff79bbd1e4b178abd5e2d366cfd935770cba56ce9614d1e4b178abd5e2d366cfd92c5abb865cce9610e86ff79a3c962f157abc5a6cd9fd59c32e674b08f437fbcd1e4b178abd5e2d366cfd935670cb99d2c25a3d0a4b178ac05eaf169b367ec962b865cce963f8968f4292c5e2b017dbc67ec962b865d2c7f0fdc685017dcc9c21ba1bfde68f258bc55e2d366b25ff56973387f4379a3c9e4b178abd5e2d366cf9c32e95b3a584779a3c9e4b178abd5e2d366b167d3270cba56ce9612de68f2792c5e2b017abc5a6cd9ab167d3270cba56ce9614))) (b 950 (b 918 (p 887 31 8 0x86507d7d74861a74746b627d745974747474744786aab3bca1982ca1a174a1 0x1e9d662af166b267d3470cb99f2c953b0762af19db25ff32974a847a7598abc59b3364b865ccf964a9d837d3acc55e2cd99b258ae19733e592a1be9d662af19acf9c32e67cb254ec19e9d662af165cd592c5664de7ce167cb077a52c05aed663f1578b3666c962b86592a19acc862af16cb3666c962cb99f2c19acc55e2cd9ab865ccf964a9d82f598abc59b3564cba54ec620ad662af16cb366ac962b865ccf964a86eb3218abc5b2cd9ab258b2e67ca866b31578cfe5ccf964a9d8277facc862af19fb265ccf964a9d8337facc862af19fb258b2e67cb254337facc862af19fccd92c59733e58335990c55e2d99fccd92c59733e58335990c55e33f9ab258b2e67cb25433798abc5c32e674b03fa77992c5de2d365cf58ecc9d4d19d2c1de9de68f258bc55e2d368cf592c59bcd1c32e674b097a7a1bede68f258bc55e2d368b2e76cc9a3865cce9613f4f437dbcd1e4b178abc5a6d165ced92cc9a3865cce9614f4ef34792c5e2af169b4676c962cd1c32e674b08fa779a3c962f1578b4da33364b15c32e674b085973e9b38426f34792c5e2af169b459735664f9c32e95b3a58474792c5e2af169b45973564b327ce1974ad9d2c23bac962f017ebd5e2d368b859d2c19d0de68f258bc55e2d368b2e7ecc70cba56ce9611) (p 918 32 8 0x3e5959505011593e50503e353e5959353e5962625062626250101a1a1a86747d 0x34766b258b287086de68f278ccd650e1974ac4ef34793c666ac99438656274793c666ac962ca1c223478cb366ac962ca1c2232d03a3c65a73564b165ace6309d1e2ed39acb59c1b8bc4dcee13596d599e235990c466ac796cad9e231987cd58f2d6406e266ac796ca82ee71775b1e5ac80dc5e26e159a2cd5932d6789d72b31f9ab25872d67b104eb91f63cb59e175c8fc3d8f2d6786e2f135990cd592c396b3c4f1789b85668b3564b165acf15c5d668b4290cd592c596b3c571759a2c866ac962b04471770acd166ac962cb674cf15c5d7ab3459ab258b2d9d33c57175eacd16433564b165b3a15c5d1642cd64b165b3a11ed0376cb816e0ed058abc417a78baed662af165b2599379f3859f2c1de9d662af165b258acc9bcf9c2cf19e9d662af166cfa68e19733e592a760d)) (b 982 (p 950 32 7 0x59675d023d23d0b31d050c5af5d9a0facd030b1ac78f1e3d023d2859 0x684bbce4d8269f49a14166ac962e725e275ea7d26430566cd592c5ce4bc5ebd428fc166ac962e7047b007db8fbcd92c761bfde93497b3e543343c9bd592c37fcbc3eb34fa4b258b3497b3c46bd59a7d2666c962cbdfc275eacc7e66c962bf83f2717fc1eb34fa4cd5932f67ca846b31f9ab25879c97b3e54c415acc7deb3564b0f392f67ca9882f598fc15eb3564b0f392f953105eb34fa4c8592c397b3d882759a7d266ac962cbd9e235eacc7e6ac96286d669f4990cd592c597b3c4eb34fa4c859ac962cbc4727841592e19733c26bac961cba54175964b15c32e67ca83eb2cd64b15c32e9507d666ac970cb99f2a0faccd592c570cb99e1f5966cd592c570cb99e233f03d0df68f258cb4d93289a3865d2b19d0df64acb64b1598e111d0df68ecd64ca268e19709) (p 982 32 8 0x101a2c1159592c352c4759353e596b505062475062236b59743e8674745959 0x1ce03b8cec1743279eca0265e071f9db1e793497b3e54c813ee47e76c79e4d25f2a6409f71af3b9e04e4e7ac79a4a82f273563ca826b34fa4b265ecf9507e4e3ec961bfe692f67ca84e9f4971cbd9c174fa4e4e4ac76706e86fb4fa4d1d933497b384f437da7d26853364b165ece7f0be86fb4281ccd8abb7f08d3e930599b258b2f7f08d7a9f4990c159b3364b165e2b5e8fc1666c962bf83f437da3b25ff3497b3847434fa4d1dc6d39acbe56ce1563cd9900fa1a7d268ee369cd5932f95b385e8f1969cd592c395b398827a1a7d268ee369cd592c597cad9c3347a14d58abbce86e869f49a3d09c6d39ab258b9c97cad9c3ba18bc0dc6d39ab258b04ce4ad9c3347a146606f59ab16099c97cad9c33428cc0deb3562aef38ce13a14660735826726d2f9589))))))
private def wt :DB:=let p:=packedRow (readWeight 10 6 581);(b 571 (b 350 (b 239 (b 184 (p 129 55 8 0x153b1c160d7892d6d0dec822ac0dec257fb40dca8e190da83c5283d6627e0b0f24151aaed8929c4b88160b19110d250d0d0a0c1f0d0d0d 0x14b282c866636366846091b29b071b241ca0a222252a44222a448446e2508566412104210d8a104822183084282208549084205c1830628047263c0809610101042418142855012804180e604081f0a0a0c282050490c321414a0a28783c2850aa0a1432b4a14281e23d410204008e6840408a07071050a180f02040a818302040810087d064140820408091cd0850383882850c0981020540408100878512ca20e08208229e04228a0a28ac31420818186423e0b2861bf03020482020102010127c40a02412106015070707484848141c2b071414111344928838208420a04a10426128119842210230b04082080a4204628102605a030c310c30c30b0d41200d282810102040344a03032828a180f0a142a81880a115a5080c181e909a041008e5242cc60c9a691242638e08688a841ca0a449249234369830c4850a52888241041308061041a4492ea31d49240f3199590fa115b7a4210482108280894205888044330866118610b10909090082a30a2c0901580f2702c404049002424544824482444222a2a264a21421482421309ca39c4b487e618d22f8c6330d8c7242f8195052c9bda60753f82930920e0410409811410208128850392820210c0a820810386808102023010a020808083161d403468f046022c040c18d08801078410837128e20c46522813b50110588430c1708186083cda0c61230da104102080bec0cb0c1a24966a24b5512624c1c20841e894110625228421083688c22082c24b07e06245a072a82941448b48940e505282e06c0a26d2481ca0a505282) (p 184 55 9 0x1f8de69391c8c06f411494e140884572cc41934161531b01cd003b8792a76411085033072511421409dc321b09834c214180cc1e0d1403ce819068f03c5f 0x335a118c21a15a30422104214888a085cf7886313c6f064c190c618c810b1042108c4506c4306612082185914a2084a128c4084109082084216041020851032829028a618458506894884204245064610425285894844204445064610422110a10b1042490c20808850290c0410483202c3528820421a108c541140bc41040229020814c10420871c3041142206144041b2aa0b09078603c20c308204102d02d1811008414513410528a148087a0370a07878282869b514fa3320b82849b229402829c9c9202be0441010c30c09232053840831831c411006c0004032fdbf4010085781955416131999fcf9b4963333354b04890912244a118244849eb4606186c10c0912312425e318079608789048484848f0788568487878d80878121218787891150cf07823d8290cc9014a1994a3902a2a4ce6661e3916eb88a4b707e5b96e66294d796e2a10408208420a071c76181101c11c348949407c41040229020844c40821c70501051083c40684c62442842289e44491044c49341220842088410884a10425286d411106058844a8754ccc8cc12129292420e021090822402e5051818c30415053416014511410c3021533880d461030c11053416014511410c30860ea0348938940f0921892430cc3e72670c30c33d01810de12461248661f39338418632483c1a4249072aaac0a55414a0a2222571a82641124113421095560522496a96d1070c444aa8444125414a0a229149240e541610c631aaf6318cf1a48260843182c4da40e505149248c5124d20769655414618c64fbc6c3244c3103605)) (b 294 (p 239 55 9 0x2642d3b0c83d18ba0a1f8241c7aa08e6ca43c34fac31e898dcf52a90962c22f6c5033897270125d0c30904dd1b848e47e1c9882b01230583c13410742c65 0x242108191063a04c11bd08098a518c84611020b56581432f02003c19024090403a97c461dd0310a10020bc2f0492f01705c8621861986008b01f8e41f0a911241ca82d440842288acb0d45a528c61462189021058104080c18304105550abc224042c30601915471040181e6120e11021084230541a090832081898c3858c20e249160f01408f4c000cc0300c0f00c0f00c02f580603c07818060060900a0180a0150c6318de379fe31a5e2318c18d93f0c2c2108452106a04844108809108185cc0a61861921879ec31e06c1862a30a924f124aa49292d80c1a90842104a420c42109411024420844282e060143030305644303cb074b0b028f0ac5657303c3c0814c0c07824247e6158d02329e318de3948cf18ccf78c6979ae50b9b014c0c1831e09063c79830f018912b4c053c0c85b74781f24444286636ac094d2249701c208421148350830118c3210c20be16140c02020a0c1e09033c00bc0a1e051e1e783e3e1e009f1800942e24088d8ccfcfe4fd8ccccc442491259a896aa46207244e909121ef10da3c3d9b60808f152a190354856107cd034b868680c6f1445f07c3ef87c7cf0480cf8244088882241111a15319a2511222e204c0007e906f906f94eb0a7580030a758a7589b660df142bf44b906f906f9f608877013e906f847b85fa047b85fa05fa0c7401fe847b8844535a229482a9f2423c8222106309c1601541fe2a83fc010ff1fe94c2a9a99f6aa154053100aa0556a4154aa9001a93527f87f8019f62e0040040200200010801004fc010dfd00df840080100200601803002008008010007e7f2fe0bc119863187830d9e30cc691242318c632049605c0c8c6624a7a42886a84884413fbf60a00d41428504403a06008088081070112200a2041050146078672108105a56a0441bdacc908a6148170325c34040430300660246030181830306064983002034401603011224b1db652380ead02944108453a94a32821212447508172841084512945a50d408484911de205913ed5db329681d15221151555275533355a5092aa82b00525a0bf02cb402c0b2fc83ad4bfeed0602c8320fbb2feb5830ca4dcbf2905400205f810205fbf0f19241cb26e60753e0a28821154a1143a7182319182920542059849241e555050821284a328529482314a3205) (p 294 56 8 0xd5d223c2b0d0c5fb59bff8361c40c0d62431cfc930f657199591c0fb3210f82715a739c611634303e5d0f94e5b86aa10cd5f21bf4f4909b 0x250514410911131210911112204aaab3320a44a4493122a120e24994da481fe06c0b4bd8cc8ad047d08ad9560425c5049618885202040bd0306c9502e4a39738704925c1f8928818810811a402a071023873911d21c72837ac82cc8078f852290f00a497f1602f90350d46a3c0f079fc86351a81ed40f09a37fe629442f8c5f7a884418c8210c40b122111118c15111311111104820190d0d0d008b8a2c0d400310080d2020240f1020081008f81fc0c24242121651a21424442440904888482228888a1224c920e0444022401e1030ba98100871200804e06006060608fe0838383868303806235483043080c92920f63065554865492092434a828a0888948f29091a222888b024504444244888494428c4484448120882142082081da2283872145182140821820d92199892916909a2212104aa446039505208d3c3468d052a2d1b2f07879a78f18147868b02341faa6665052a0b29ad514a2a9f24131e4221064290e205908908860a88509189088888908246cc222c2c6a3332214120988a6b445290e2ae4847910e41881649145446c48481248b413444014141474142c224422222218a21446424222091b2c1c8965b6889881cda2594e3481c4222a226617a609088c0c111189099a8911884950504104c04c0404c23024c0882021026177020d10c0c0c018ac807c80c06060c060c150f30168c06168d870a860f0588c618618605c78188104809318340410184612430208a068a488894708c668c2290948cc120c30c30ca9e555f091a41c8a830c60c30d11460d9050142c24246e1414021034441a486400900844181a00b420041988830c018b4cc183c3c3031a4072c42603030b448086030363c18300a186c22254841d090909090901aa032d0543018c0603061b09051e030602430906430f0f04412c4040400839302930402020404004b0d8d84028286ca0a050800e30a0441830c30cf0cf03918f18618324317309203618618f4c739e0862614cc14524926454620906))) (b 460 (b 405 (p 350 55 9 0xa15033622c8f07d72191187a6e1819e812a919365653288fc74091d02a780a980fcac1c8bc96be0fa1c96b518a8e4e1f5fb1cac1b62958b2761f8a0b478 0x4851249241c0871c91010411649a50815414520859612c10c58356c2496d34883a82021641041014828a28b40810470ad12492a08212210386b040a1641041824028a28b42c0b04104082181183881a239c41084a1208a30a529088431216239cc108c41084a418108508220830b458810204014c142850aa01011c1c20208604c99370102042e342090faf7618631c62648842408c20b11ce40842128aa20cc294aa4288a3130b0b1990888628851091888908891889024e1c141020406101cd0204a07070e5050a341a3468c1828a38182c3c218c420842311460c6340c2f38281081020407341c3a81c1c51c38603468d701821c0818087c6421024a1cf4630a52b821184682042c85dd0445548c22444221219a22141991a11884ec719061c71078e338411310410409010a1080d3ba088909aa05848888426a5cb2c346820e390bd181830e423060c303870c0f8438e0860820850ca08a0ca240410504044082434210863084232844210808428221070b08e710421294614a5421052a0780b594141084250e735185295c1084e70842caaa0a0a10204840a0881106108884104216a7f058c318d57b188413c6960c40b02110841b9473a2906098e184621882ce381082081951cd42880e1c760a29a4082057062835101085082094165246124a241c12a213110888893184c20212841040a60c61020815060c110a28b08a041045041a111dc4244086641084210480d10409902518231858e86c2282314a424409004201081020383903c408501c1c12e0810220047810789249229a481c1008410208224540820a098184106062260906069c0f044143400a0340a02813828080300d03c320600c07514056018500280a00c140c006150a29b20f00801014001802010180802020040605020280806010084d0420611418a1900ca4082027860c261020208418082198206848884444246948488c812555541420611450628640329020809e183098408082106020866081a4222111291d2144434204910888848d28909119108264122a285138442c212c4423113209249125448a49240e24924ca40e2442111391a55622322104881084510d0a91048420c441044205) (p 405 55 10 0x12f3dda646822088654511a180521d07c1997a2c597694f40d03411e45390550a518438243786d418d724877394313b00c12cde18178434561484a4c07e224743387e20c79 0x200208800800081f03e004008300a007e5000104203d1006002084103d07a8004107a0081e85c00e901004010040020381e0981213010020080403c103e40801e0b3e4040ab70600128178803001800c006000643d2f8870c8204105f1006001800c1b410402fd17e8bf60804105d6018104003c0183e3163a36003a4024028080100200400101d028004140100100201402e7c80800803e7ec040090baacb2ca0a24916903c618c6abd8c4209e34b043182c0008400800107c1f00401138040f42f280011f4010801846118408401000107c17454007480480800a020040080100040740a001050040040080500b9f20200200f9fb012170c230c6abd084209e24b060b11089549129844611842410842394421094230a52c0a11902da318c653d62107d2a0c62308463042c222245382a681114442842509401400a00050a00a019023032004d8a0026f2009189187e059cf2898d40098c48d31898d4009b04d940123091898c650004e8040404040a080614041406030414f40206062280183002860c3061831e3d52af1e0bf0c1817ef1e7513a886547942352350c188d43a8a35010c60c1c105f8c19d4455f11a86e1a0801050a280041850c28414514596b2c8d339641050415c74e3a30d596a28cb2c5142cb0e3b6585961051450a28fbf493965836602e00401018040201814080a010080806008280204c2010217c008140226129128a2cb60e249169249240e0844889988889988252003e384a1001480a900a903f803f8007f0422073007c70a54162703f801fc01fc0db703e38b7d879a0446ebf147aa63e383d747aa63cd0f54c7aa664807f003d757b8879a07aa642030181818543c78a0a0a03878f890901e1e1ef0484848302939383a2242222255244a2268246094894492603f0000ee90100401004002078260484c04008020100f00e093f2080100ebe40400e038a80589844242420200458a6860d4c2010107858594c54584054407038a8409c88542248928c20f07060c18a8f074c9930778888a83871e18540e41f888b00706a20878888849108ce84865188849488270b460202020387a225022701010a020381c7c2a0d0d520d0c1a0d166462146d11881061041031433030c10540c1b041092060c52e320820ca03081a0882108452a8821185304860b824210c8085c641088422886a418529442288640bc08280e0e0e282301460a28282a119215962816161a04281c280480888a424c3148c1e0e0c183151e0e993260ef11115070e351e3c7aa0720fc44580c0350c83fc0c49a8b769c4a28a7e03e10040871050e0e1c326680e0f3a81e6454a8e262411c1c9f213041e108212844228c294b0430a1700d80c0b40f01e02400c0785a0090a10895a01e01e16861c6985a167166598b41662e8598781202840da5a29c1662e418180c0c3c020a3c3c3c582c3c0c06782444200f0f0f9c38381e18181cfc6419112a908a8a98484884850424aa4222a2a611222211092a9108a8a98445104242684c6d06e0dc1b80085d0986300b45d448240240480ba630318630c6240480630114806b05c2084219942208840c6343082221030b0410882108445104a22852950842088685842084219942210818c6861102285d1e9e8b0686810387109e86030310842424260706060c0701e2210841084211942210818c684110818584318421084a1094240a52a108210890b084208421184a110840c6341108285)) (b 515 (p 460 55 9 0x3796ac5062253ef4721b84a132e9d06837a22594e212998566882112860bf7c5502045868f5f083374f0dcec8c30ac47434840be69e22f82e561b10de89c 0x105040a1428104107822e3050a02900a344281080408489043c28483d0a101c38704207813e241e20794f890a141008e140a1f131310e23387407e43a1d3f0e1717e45c5c3c2574310b171160502108462281208480a38a528e710488805e0e1c10510500640a088052c24489181c0420a0fc1c1c06160ac805dc1c0e0e39141c40070edc0907222230073832315c071121210101002058c0a8c10080827141027128c121c1c1c20150e1240111108888868f0488919199910482445128b20e55414504442af446266cc42674121182108a750a42a98c330d0230a16230951131c80e2321289263901d2148524b09e2580802033108c848005ac008010041280a640520205214920290a41481023854170541042a20851c392a030c308260c4024061200d0210410404310a0520620619041022811860410c1a24924c07c4a03841041101048401a084108c8606818d8c408840b0a101428108441190808202c50b16422245819308101f1883184443384204214210c618822204160a1113650b33208488445442ccc228a24122893496da60e00ff3fc1fe0087f8ff9f63fe7dafd9f62003f07f0046005c0330cc023319bfc66ff681a19c402034004024cc007f0e330c5a227509984e017e97e0bf4018bf4bf7bc4bf7bc57e17e23dcc057e17ed1ed7e0bfa3d91ecc057f97e8bf91ecc051ec65a414b1269b6925184a20ffa7f97e8ff0083fc7fcfb1ff3ec00dfa9f67f8ff1fe3fc3fd7e9fe3fc7f87f9fd17121119191a4188480661980466337f8cdfed034338cc402034004024cc019e6618b4542661f898420842208ca21026046341084230a40b1088860a8851188889088889082600018fe83e87f40187f46027c47f67c4018019ddcfea7943f43f45e80187e84005e87e81f41f46444222426a441221144422262209e8600fa08000c1e803006100a004028000ca0020c4180c6ee224bb80c17e8600400060f401803080700201c000670020640d032001f4c01002001f440d0010317d280f23f0fc0a3a02816763f9d816760541cec0abd418144e003a05b85e82f40182dc018018200ac42f4ec44000182002004dcec41371371374185e880001841824813719082108c251048328318d08421030b98821041312820c28e30982405b282a954025500255d4957520113fdfeff013fc017fbfffdfe80098005ed17b43f800203f00fc0008002000104027f327ac5ed4f58008001000407f06f1af78fe608007e903f80fe00401f207b01fc17e07e90ee3904104027a60cc40821022214cf0e28e1488082305141a49841d4aa01003542a956a8fe130890884490a0240004004ff3fafd8a80100100002100100080180280200500100000b8020030007f8801000008c8108184208020945404085a0e10302390c02586) (p 515 56 9 0x34395ca78329b2734a4e4117024a42ccc4663949d1f126a84a734a4e3d84a221822236780d1f8dc246da8938604a86dea9b469692abb064116f2d41979eeb9 0x904211453d08c3184641182105e1282c0e040200215099b0d808020103a1d490d2693488098072e0684f09899285838202004544db1b0201010987475b0d2d2d240980e203422208421284a158528a820844421441642122a22a6562a23332228109415221a211a611443a3113114097048121883e0f83e034342d01703e0fc703e0ac1586e1c9b01c8722b2d00f8180f81a54818278ac3d0f83e12048120170c45c20803048124e8480f44301810908108423d0c4820480c04859018310f82b8810410a381054101ae1861041021083046161a86038386c40404009306d30402020b028b025301070a6ba1080886c38244074231a40810043a60798404083c510cc0670e1c0681110021e878884612007f87f83fc0083fc3fc9fa9f63f87f13ecff0bf47f82004000084140083f80080083f97f02002003210202850a0420f045c182c8132971224182061424043c44222a22a455161165112a0908b48868a9045552905884c42443222a21161a22223a3681261909004010001100401fe7f904400808030140100bf20040100c0400400c0601c0101007f1002b0c3071867860c33de30c4424910c30a2143415e28140a00a1b0a258320c86440201a5f0c820101f4fa278a09c0eb42001c345013c10101002083c0a0562264c14555506245509d8dd4bf85e860988ab20ae090243107c1f07c068685a02e07c1f8e07c1582b0dc39170390e4565a01f360e407c9c030a91587a1f07c240902402e188b841006090249d0901e88603021030210847a189040909c210242c8620d8571640820851c082a080d00c30820983020821835c202020041c4c040e07982010103527356a383f2b2740440e1c6a78232711a36a449038ca44b20e89124a28a20e08425082338f42308719a8650c8471241686e0e0380c0370dc0f0403c1f40a3d420040100534b05314c80101f4081281404010857104082147280d80c308204618a3434992207042108c30a85414a26098c104c42842e33339621f56556969a38225630924492a107018c0281c1c10a4c030301819482238222c28543004942804bc0a231040618210829a0a28c228110404210208408086854410428e1c95019018610443061051024030684208441104a0d031918c305861040c3042105342080c30c821430c40828344c51039158684820200466005e00201010882088880a011110048c40b82c081c044440818619e19e204205965a1e49630c10640706841084a128840c651209463082412042082c222a2a34332a66142231091020618678678810816c165a1e496106413068202040850214081022508912062830605060440610220ff03e1a1e18240a0a1a1a060b9212a81a0d0d0c122b2b34a83b4416342e120a16091186208202238e18e1c80a28ae0ce0c198a064181604901a727564e2c0404282805d21d27d2281414865656292929560a50095252090b5059821f2a0a111041084a1298840212920463088a30c161116161a20960b340919084c0b0581a0d068080a081b91c1b8e018371c3a0d86c100606818100d850011302141830602803a008282880b302c59480916065898207)))) (b 792 (b 681 (b 626 (p 571 55 8 0x250f0f170f2f1b176157251b751b25171b4d390f250f0f391b7f25391b25570f250f0f4d394325251b0f17170f79d51b7baecbd6254c3e 0x4c330a450f820e841dede05ba065c8cf35c8a24b89142dbb6052c85f9a2521e862980659689962460eb338c33291322912c071998395f22852b87097a642b0a198e622a083914b95b22852ac719843d52f052a6450a538bf2fcb650cb24c0f2987097a5c9745d283290619143d183a206500f4314af228b27e450a2f92849ca43d0c52b8cb234a72b48a649e262450e4e8bf2a8ed228b272450a4d8c12287268981ea5217e4f93a4523320c971b2500f2c0e5419282fc9a3d0c52648a3c931988892e4516490bf259112548a3491926450e480cd228723e450b1a0e2dc42c33285810618421284a14c11514a60502114210bc4a160e08080115046c176c0804041d1d6434b4b4902608038d0895655052048410c543518528a410f054108a17840401c1c081420447c050f0f440f8f8f8804148f088040810043933098404084ec0492240c1951280a19781c4890f7058b8b860596d06db0180e028e8e931d0eb8140f8d130eb80e8444524a380e86445434c4743d462128926d2956d92883) (p 626 55 8 0xf2f1b43390f43250f25431725890f571b572f2525cf1b17252f250f39394d251b7525172525252f250f0f571b172f1b0f2f0f0f17251b 0x1fd067e0ef534de24fb9bc29f43a5443b9a5228d3e474a6e6f9145fc033dcf61969f34a451a7a0d95007f3067918d3b073c460a729d1fe481be0be14ef922450e768c0439143eca94d0bf4c9a43bd2f229bec06758c0439143eca94c48a44ea91429d23052c439143ed2922913a05fa56451273ceb22879525896c39cc335203a518358d5495226e1c6341c43110831d0f291693da9396450bc8be14e1222780e700cd4748a24df9e2450fba0cdc9b0b61e28b166d8e345113228b36861a24851de8891479b337c8a1cd891429ae33d0d42d08350d740d004c48a5e821da830facc214d517e450e6a4df228734e6f91439a43bcfb22893445f9fc3e803cf06670bf3e0e93d1693dc8a44cd9142e6300532c5f9e645126548a16f81913328c53009bf07920f21b0298b390be1cc49c42)) (b 736 (p 681 55 9 0x94361017a26662f3f8404af726984202f1798420253095cae1b448bc4a571298436390d8943610178bc362f3a86c36431c8e45e1b2b90c36102186c4a1b 0x652b72930e9ac8a16660d32182dbab04a622fdb430da231108718d0710c75c9686c714b247368a82b2704786721c8a4a87538290398851ded9224724706591ad5b606f2cead915ea6033a3d2d094bec41b2d61bad74b66c2d8792ec78332e07368cf37074b07191cda1d4e02b0e619a9021477b50a89c11e19c8722ad3224724724562959183acce3b4d3228f4a87538066a40851ded29149ca41a51684c5378949c5fb3ec512930ef670dd668cb660df569392834906cb043a463bd973616c3c590634de4d221c91eb286721c8ab248cc92f0e057150564df22914826f0a8f8ea700cd4810a3bd8e392388dcf1229b47867b1a77128ecf137874685fb106cb0c65aecf6228c967568746077b0abe1bac1afc6faf09a2f3c0545877b02bd9e05a2b3c054505f9e03a273c0589034448217ead12880ef5d18c250f9bc2a1c2fd704c0943465ad877adc61ad4b3ab4de914ba19228542e450a850cb580ef5a4c435099c2b2ace6f168410e454df228b41c73ac66f12834de147029a5e97270abaaf9bc8a0a384bd2e209378d40e6f0b020680d5630d5554c8a350091429ff37c8a1cfe9142) (p 736 56 8 0x43ed2b10102525101b101b1b101b10251b391b251b4d1b251093612525572f43574d19101b611b25571b101b107f6b1b1b61434d1b254d43 0xaec32e2c3be093c0d5d45dc530fc5711c396ac370cc2f0ac4f12c27081c25ec1f06bd15dc0d7dd0d9243709b983b3035c9719bc3ae1884de1ede0d6e9e02db01ad737855a6780b6806b3cde16ca0d649e26f0eb1cde15621c25ec156016b0cde155f9e26f0eaf4de155c1b26ac006ec05591eadcf0155a9e2450f5806ab8f2a78e37e9133adf23d0c4420c7752707556196f41defcbec61bea4526aadbb2287552789143aa63baa232df13c4df22915485fb767812a88ef7b9133acde355017af2bdaf420e6f9148a9e3ca5aa38e379dea3e9c5e0b4c06a6cf0154a1c25ebc48c1d4794b6f026a4cde15471c6ef0ea30e12f5dd7620976a8645459bc2d101a8337859f833b877ba13c17ee9186e61ec98b7645329d166868cb738ef744eb5448a553e9142a7b22854f13b1dcee17ee5b766f9149a763bdc93acdf228d4e8b343465b8ea89147a73378523adfa343a6e3edc16f91d6f48a3d3619c8722add9146))) (b 903 (b 847 (p 792 55 8 0x102510255725757f617f392f2561432f2519ed1b43b1932f57252f2f6b6b434d1bcf2f2f102f2b2f5757102575102510d92f891b101b1b 0x3a506d20e16e87d18368add9e03b4230692925bb3c4df22916826f9143b3e3068f9e8f83390e455bb2448a5d9e17eebc7e9dd1878cf0f5c7add920cb3b75e3e3f8fda2dbb2448a4d9c1dd9a19743d108418f41b7648914cb3630e853c4902d9a1def4b744b333c4de1d981dd961973fd00989224526cb8c39f4f137c9035961def49204b2b3c4de1f286f0b91b27930eec08cb9d6763d8fcc65c39813031e72a05d7915bb3c49122af187320ac98ef7a6479349035921fd8c1fb38ca54b1e862cc861cb484b76789224546c70bac80ef9b8cb9b66a376556ecf12448a75919e2489144b203be662ee693c491229163c6cb743b1c3be676e89636789224512c60fd98e617093142dbb2448a547062e5ecb07760465cbe48914a9dc3bb042fc91228d62c7097b2c1df2e9207b15228562465cac77cb06c4906e97870ca32a1fb27ca54b1eb269e24852c45bb2448a25879be489144e181b0a2fdbb2409c21b2486e12c1dbb2448a25821dcee17f25262489148b0232de83be4991c912291c0035fe789bc3afc4c0c7908dd900ff4ee3f2448a5efa0d7c922450f7b073a98637e398ee34a58f43110831dfe968f25d8f17f11d704f122ab5ea7217e7812362b9356363763030e2f8116661ceb229b5e7190b5906bc48a15779e02) (p 847 56 9 0x3590c365794894ae39218bc36101caec72393f934ae391c9ac5e1b2b86c361b1c8e51257081fcae251ca245e2f308e4ae1b3590c864d129ac36571c9344a61 0xbb53854b4f0fdc2f076ec91229576465e125ba72451aec48a15d79d865434b3962759148bac3f6a42ff0030702406ffbdb9c7aef5bb8c3b425a3c2ae3ce9ca58f43110831d513c490edd572e450eea395279863f6f92448a45d31837e9e24816e90fda90bfbec9035d11fb7c9204ba1b805e783735cb183799145b99a6ce090eb6e3291b60ddbc6d43796661cebb7ce722a550b6d521c6dcc5b96306ec7b48a2dca93c7f9d4c31bf75dc36fdae48914cb92376e8e36e5b8c8a3dc89b47f1fa75dce489148b8f50af2e2c8a2d42db86edb14816e2cea3f0ddae16727ca32448a55c41bf6a91448d9b30570e6d1fc7e9d76d9224522e148a15c19e028bfb2051b366da46ed2c5b816ecf12448a2dbf183671b4f41b9241b27048674d964837a93607b6c82fecd3c4de477c0dbd1836417f63194c6d8b5f3db59914cb78618fc7ace7a949122916ec60d803b74306c2db4de2db930c7ed485fa7673d81b86de6f922453637eba59c9e25b51835e9bc48bfa90fd39eba37967ad4904db4c846ed727816d9ce090eb73a8fda5c9045b29f82b63a90bf4e9eb39b5e4118722956c05fd63539e26f1ad79043f6afa849035ae1bb56197559e26f1ed6adba6876b0779db545b74cd346ed28c62ad5cde15aa1835217f519e26f9208b527ace73c4902da81834fd42dd9be481ed38df37876986531b4a1bb4b9e26f9209)) (b 958 (p 903 55 9 0x15cea933090d124d30984d66b3a9862a572bbb486432695cd64d218bc9a9d4493472573095cae2512b8c4a1b2195cae43309ac201012894d6432190cfe2f 0x60eec074e646b1ab9c9bc8c1a2ff77dcf603a732358d5ce5ba5e0cdec619c285eebb9ec074e646b1ab9cb74ec17dcf603a732358d5ce4de4e0a1d3991ac6ae706c122fdd78fd3bdb8c3db0e9cc8d6357386e08ec074e646b1ab9c1f038bfda8e9cc8d635739379381bb01d3991ac6ae72789bc9c0a30767d80e9cc8d6357396e958105fecbb01d3991ac6ae72782b018c3d8f603a732358d5ce4f1229780bb01d3991ac6ae72789bc9c0259bac2ff5e3af5c420c1d51c6341c431f5b2951a6024349a363a732358d5ce4f0de0019a901d3991ac6ae708bfe3c51e3a732358d5ce117f8d2e9877eb073eafaa1d7a91a534183a820c981d3991ac6ae72dd9157bfa3a732358d5ce0d7f074e646b1ab9c1afd8e9cc8d6357393c0f7e9f97e074e646b1ab9c22fbf4e3bf482ff46358d5ce4f055f62cdd6e986b1ab9c1efa8e7d28d63573835f41ac6ae704be63a732358d5ce4f03df21c25e7b8d21dfa22cdd1e806b1ab9c9e2453e383e12f3da30cc5d08e9cc8d635739229b7c474e646b1ab9cb747bde384bdcf96a2dee34877e786b1ab9c9148bda30f3a3a732358d5ce48a4dec98874e646b1ab9cb748bd6338fbcdd27cd5bb22917aadd9143bd36ec8a1de818398dec619c121a1796e478fe207bb8498e08c71f748b8add92168bef172e1de79202bcc3072b6ecdf240d79480e529e1fb93aa24822f24e090d462fba36ec9045e376c5fe4add9206bb232f1a3bf1d2dd38e848a4de217f909537b1867048685e30af841f381bc137c901ddf9be480f38548ee8ef2b8cbc57172a4de55de76c5fb766f9146bbb385323bf13378d1c0a697a5ca526f1aee4e1529e2304a9c38ee691ed6ec8a65db17f86b744) (p 958 56 9 0x80d1c86938a9349a11359d5764d76985627f2ba24ae4358a74369d35a24c29335a249a6b0da24ae43088e4229d3f90c367f358949a4d4e95d624d71b64ae93 0xc89387e6407da3dfe902dd78ffbe307823e7e3dcf603a732358d5ce5bb54490ce439c3f3203f252c7a210631e4bb1e239816ebc7fdf183c11f3f1ee7b01d3991ac6ae72ddaa2789220c84307823e7e3d80d904f581460f047cfc7b01d3991ac6ae72dd3b200eff8101f6fd975e3fef8c1f58f64c7d23390e450fbdcf603a732358d5ce55124378ffefec06b1ab9caa07c7c327dc358d5ce5ba3e3d071e441e8f603a732358d5ce5ba563b883d1ee7b01d3991ac6ae72dd2f1d0fdf50efe30bf75e3f4ef9de5441e8f60358d5ce490946cf43cf209d6883d11f1c8f1f45d78ffbe307ce7afc0a58f4420c7d80e9cc8d6357396ed513c2f8e3b01d3991ac6ae72ddaa09c6e2fdd78fd3bf30fc59fc3d80e9cc8d6357396ec908e36177e51c3e41d3991ac6ae72dd920cc6a3a732358d5ce5bb24118d061f8c77f8a5e1d3991ac6ae7248914dc663a732358d5ce4df24118c86b1ab9c922451b188d9e79042fdd78fd3be5c41e8f603a732358d5ce238c2ebc7fdf183de883d1ee7b01d3991ac6ae70fc5fdc858b8787fc75f745ff73b9e3fb0e646b1ab9c9e0fc5be8f73d80e9cc8d6357393c158b05df6fda2cfcb1d3991ac6ae72dd9e0dc57d80e9cc8d6357396ecf04e2a1b3d81d7d91c3d4ec074e646b1ab9cb74ec523c3ffc7f603a732358d5ce158a05df5eebc7fd61d3991ac6ae72dd9e0dc4e3a732358d5ce4f03e26177d5ee474e646b1ab9c914ac4bdc8589061f4c77f4a5eec074e646b1ab9c914dc47d80e9cc8d635739379188bb01ac6ae72451b0f83887b01ac6ae705c3c0e1d1b2171c25ef347ef2fb01d3991ac6ae72483f0e0c3e10efe60e9cc8d6357392448a661b1ac6ae72489146c35dc85867c91dfc617fc5ec074e646b1ab9c330c0d9e4773d80e9cc8d63573856171c3c70f0b4bc358d5ce5bb3c0f85474e646b1ab9caa07c2859ba25abde384bde25303bf87d80d6357387e13ec074e646b1ab9c9148bde5aba259be0384bcf68c342f843a732358d5ce48a8e121d3991ac6ae726f1ea5f707af683d1083abfe3c2ae3ce9c31f80638fbd8732358d5ce4f0b611196a7a1480a8e70efc5fa77beef07b263b9ec06b1ab9caa24857087603a732358d5ce5ba460fdec619c285ef7b9ec074e646b1ab9cb74e)))))
private theorem chk129:chunk atoms clauses wt 93 581 129 200:=cS (by decide +kernel)
private theorem chk329:chunk atoms clauses wt 93 581 329 200:=cS (by decide +kernel)
private theorem chk529:chunk atoms clauses wt 93 581 529 200:=cS (by decide +kernel)
private theorem chk729:chunk atoms clauses wt 93 581 729 200:=cS (by decide +kernel)
private theorem chk929:chunk atoms clauses wt 93 581 929 85:=cS (by decide +kernel)
theorem cut {zH zP zQ zR zT zoPhi2 zY za zb zd ze zF zg zg1 zh zi zk zl zm zo zs zU zv zX zy zyy zZz zzd:ℤ}
(h0:(ze>=0)) (h1:(ze<=1)) (h2:(zi>=0)) (h3:(zi<=ze)) (h5:(zb<=zi)) (h6:(zH>=0)) (h7:(zH<=(ze-zi))) (h8:(za>=0)) (h9:(zh>=(-zi))) (h10:((za+zh)=((2*zo)+zy))) (h12:(zm>=0)) (h13:(zm<=(2*(zo+(2*zg))))) (h14:(((2*((zm+1)/2))-(2*zi))<=zk)) (h16:(zy>=0)) (h17:(zy<=1)) (h18:(zF>=0)) (h19:(zF<=1)) (h20:(zzd>=0)) (h21:(zo=((2*zd)+zF))) (h22:(zQ=(zd+(2*zg1)))) (h24:(((min ((zm+1)/2) ((zo+(2*zg))-zm))-zi)<=(za+(2*zR)))) (h25:(((((zo+zg)-za)-zR)-(((max 0 (((zo+(2*zg))-((zm+1)/2))-za))+1)/2))<=zQ)) (h26:((-((max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))+1))<=(4*zT))) (h28:(zg>=0)) (h29:(zg1>=0)) (h30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0))))) (h33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi))))) (h34:(((zT+zk)+(3*zi))>=0)) (h35:((4*zR)>=(((-(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))))-1)+ze))) (h36:(((zb=1)/\(za=1)/\(zk=(-2)))->(zR>=0))) (h37:(((((zo+zg)-za)-zR)-(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2))<=zQ)) (h38:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ))))) (h39:(zyy>=0)) (h40:((zg=0)\/(zyy=0))) (h41:((2*zX)=(((zk+(4*zH))-(2*za))-(4*zR)))) (h42:((2*zY)=((((zo+(2*zg))-zl)-(2*za))-(4*zR)))) (h43:(zU=((((zo+(2*zg))+zT)-za)-(2*zR)))) (h44:(zZz=((((zo+zg)+zyy)-za)-zR))) (h45:(((zX>=zY)\/(zX>=0))/\((zY>=zX)\/(zY>=0))/\((zX<=0)\/(zY<=0)))) (h49:((zg1=0)\/(zzd=0))) (h50:(((ze>=(zy-(4*zyy)))\/(ze>=(4*(zg-zyy))))/\(((zy-(4*zyy))>=ze)\/((zy-(4*zyy))>=(4*(zg-zyy))))/\(((4*(zg-zyy))>=ze)\/((4*(zg-zyy))>=(zy-(4*zyy)))))) (h51:(((ze>=(zF-(4*zzd)))\/(ze>=(4*(zg1-zzd))))/\(((zF-(4*zzd))>=ze)\/((zF-(4*zzd))>=(4*(zg1-zzd))))/\(((4*(zg1-zzd))>=ze)\/((4*(zg1-zzd))>=(zF-(4*zzd)))))) (h54:(zs=(max 0 (-zoPhi2)))) (h55:((zd+(2*zzd))>=(-zi))) (h56:(((ze+zo)+(2*zyy))>=0)) (h57:((zm>0)->((min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))<=((((((2*zQ)+(2*zyy))+za)+ze)-zi)-zm)))) (h58:(zd<=zP)) (h59:((zP+zd)>=0)) (h61:((((zg-zi)-zR)-(((max 0 ((((zo+(2*zg))-((zm+1)/2))-zh)-zi))+1)/2))<=zP)) (h62:((zd+(2*(min zg zg1)))<=zP)) (h63:((((zy-(4*zyy))>=(zF-(4*zzd)))\/((zy-(4*zyy))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))/\(((zF-(4*zzd))>=(zy-(4*zyy)))\/((zF-(4*zzd))>=(((2*(zP-zd))-(4*zyy))-(4*zzd))))/\(((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zy-(4*zyy)))\/((((2*(zP-zd))-(4*zyy))-(4*zzd))>=(zF-(4*zzd)))))) (h64:((((2*(zzd+zR))>=(2*(zg1+zT)))\/((2*(zzd+zR))>=(2*zoPhi2)))/\(((2*(zg1+zT))>=(2*(zzd+zR)))\/((2*(zg1+zT))>=(2*zoPhi2)))/\(((2*zoPhi2)>=(2*(zzd+zR)))\/((2*zoPhi2)>=(2*(zg1+zT)))))) (h65:(((((((-zl)-zo)+(2*zzd))-(2*zyy))>=((((2*zT)+zP)-zd)-(2*zyy)))\/(((((-zl)-zo)+(2*zzd))-(2*zyy))>=(2*zoPhi2)))/\((((((2*zT)+zP)-zd)-(2*zyy))>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/(((((2*zT)+zP)-zd)-(2*zyy))>=(2*zoPhi2)))/\(((2*zoPhi2)>=((((-zl)-zo)+(2*zzd))-(2*zyy)))\/((2*zoPhi2)>=((((2*zT)+zP)-zd)-(2*zyy)))))) (h66:(((((((-zl)-zo)+(2*zg1))-(2*zg))>=((((2*zR)+zP)-zd)-(2*zg)))\/(((((-zl)-zo)+(2*zg1))-(2*zg))>=(2*zoPhi2)))/\((((((2*zR)+zP)-zd)-(2*zg))>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/(((((2*zR)+zP)-zd)-(2*zg))>=(2*zoPhi2)))/\(((2*zoPhi2)>=((((-zl)-zo)+(2*zg1))-(2*zg)))\/((2*zoPhi2)>=((((2*zR)+zP)-zd)-(2*zg)))))) (h67:((((zP-zd)>=(2*(zg+zzd)))\/((zP-zd)>=(2*(zg1+zyy))))/\(((2*(zg+zzd))>=(zP-zd))\/((2*(zg+zzd))>=(2*(zg1+zyy))))/\(((2*(zg1+zyy))>=(zP-zd))\/((2*(zg1+zyy))>=(2*(zg+zzd)))))) (h68:(((((((((((6*zk)-(4*zl))-(2*zs))+za)+(11*zd))-(4*zo))-(za%2))+(28*zi))-(6*zb))+(3*zP))>=0)) (h69:(((zR-zT)%2)=0)) (h70:(((zX+zU)%2)=0)) (h71:((((zg-zyy)-zZz)-(zX%2))<=zv)) (h72:((((((zg-zyy)-zZz)+zY)-zX)-(zY%2))<=zv)) (h73:(((zg-zyy)-((zg-zyy)%2))<=zv)) (h74:(((zR-zT)%64)=0)) (h76:((zg1%2)=0))
 :0<=((((((((((0+(zk*3))+(zs*(-5)))+(za*1))+(zd*3))+(zi*11))+(zb*(-2)))+(zyy*2))+((za%2)*(-1)))+(zP*1))+(zv*1)):=by
 by_contra! bad
 let zdv1:ℤ:=((zm+1)/2)
 let zmm3:ℤ:=(min ((zm+1)/2) ((zo+(2*zg))-zm))
 let zmm4:ℤ:=(max 0 (((zo+(2*zg))-((zm+1)/2))-za))
 let zdv5:ℤ:=(((max 0 (((zo+(2*zg))-((zm+1)/2))-za))+1)/2)
 let zmm6:ℤ:=(max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh))
 let zmm7:ℤ:=(max (za+(3*zi)) (max (((4*zm)+(4*zi))-ze) ((((2*zm)+za)+(2*zi))-zh)))
 let zmm11:ℤ:=(max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))
 let zdv12:ℤ:=(((max 0 (((((zo+(2*zg))-((zm+1)/2))-za)-ze)+zi))+1)/2)
 let zdv13:ℤ:=(zh/4)
 let zdv14:ℤ:=(zo/2)
 let zdv15:ℤ:=(((za+(3*(ze-zi)))+1)/2)
 let zmm16:ℤ:=(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze))
 let zmm17:ℤ:=(max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1))
 let zmm18:ℤ:=(min (max 0 ((za+(min (((za+(3*(ze-zi)))+1)/2) (((((zm+1)/2)+ze)-zi)+ze)))-1)) ((ze+zo)+(2*zyy)))
 let zmm20:ℤ:=(max 0 ((((zo+(2*zg))-((zm+1)/2))-zh)-zi))
 let zdv21:ℤ:=(((max 0 ((((zo+(2*zg))-((zm+1)/2))-zh)-zi))+1)/2)
 let zmm22:ℤ:=(min zg zg1)
 let zdv23:ℤ:=(za/2)
 let zdv24:ℤ:=((zR-zT)/2)
 let zdv25:ℤ:=((zX+zU)/2)
 let zdv26:ℤ:=(zX/2)
 let zdv27:ℤ:=(zY/2)
 let zdv28:ℤ:=((zg-zyy)/2)
 let zdv29:ℤ:=((zR-zT)/64)
 let zdv30:ℤ:=(zg1/2)
 refine close atoms clauses wt 929 93 581 84 chk929 rfl (b 26 (b 13 (b 6 (b 3 (b 1 (l zH) (b 2 (l zP) (l zQ))) (b 4 (l zR) (b 5 (l zT) (l zoPhi2)))) (b 9 (b 7 (l zY) (b 8 (l za) (l zb))) (b 11 (b 10 (l zd) (l zdv1)) (b 12 (l zdv12) (l zdv13))))) (b 19 (b 16 (b 14 (l zdv14) (b 15 (l zdv15) (l zdv21))) (b 17 (l zdv23) (b 18 (l zdv24) (l zdv25)))) (b 22 (b 20 (l zdv26) (b 21 (l zdv27) (l zdv28))) (b 24 (b 23 (l zdv29) (l zdv30)) (b 25 (l zdv5) (l ze)))))) (b 39 (b 32 (b 29 (b 27 (l zF) (b 28 (l zg) (l zg1))) (b 30 (l zh) (b 31 (l zi) (l zk)))) (b 35 (b 33 (l zl) (b 34 (l zm) (l zmm11))) (b 37 (b 36 (l zmm16) (l zmm17)) (b 38 (l zmm18) (l zmm20))))) (b 46 (b 42 (b 40 (l zmm22) (b 41 (l zmm3) (l zmm4))) (b 44 (b 43 (l zmm6) (l zmm7)) (b 45 (l zo) (l zs)))) (b 49 (b 47 (l zU) (b 48 (l zv) (l zX))) (b 51 (b 50 (l zy) (l zyy)) (b 52 (l zZz) (l zzd))))))) (Trace75.append chk729 (Trace75.append chk529 (Trace75.append chk329 (Trace75.append chk129 ?_))))
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
 ·change 0<=(-2)+(zb)\/0<=(-1)*zb\/0<=(-3)+((-1)*zk)\/0<=(-2)+(za)\/0<=1+(zk)\/0<=zR\/(-1)+(za)<0\/False
  clear*-h36
  first | omega | grind only
 ·change 0<=(-2)+(zb)\/za<0\/0<=(-1)+(za)\/0<=(-1)+(2*zi+(zk+((-1)*zm)))\/0<=(-1)*zb\/False
  clear*-h33
  first | omega | grind only
 ·change 0<=(-1)*zm\/0<=(-2)+(zb)\/0<=(-1)+(2*zi+(zk+((-1)*zm)))\/0<=(-1)*zb\/False
  clear*-h33
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/(-1)*zg1<0\/(-1)+(zF)<0\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/0<=(-1)+(zF)\/0<=(-1)*zg1\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)*ze\/(-1)*zg<0\/(-1)+(zy)<0\/False
  clear*-h30
  first | omega | grind only
 ·change 1+((-1)*ze)<0\/0<=(-1)+(zy)\/0<=(-1)*ze\/0<=(-1)*zg\/False
  clear*-h30
  first | omega | grind only
 ·change 0<=(-1)*zP+(zd+(2*zg1+(2*zyy)))\/0<=(-1)*zg+(zg1+(zyy+((-1)*zzd)))\/False
  clear*-h67
  first | omega | grind only
 ·change 0<=zP+((-1)*zd+((-2)*zg+((-2)*zzd)))\/0<=zP+((-1)*zd+((-2)*zg1+((-2)*zyy)))\/False
  clear*-h67
  first | omega | grind only
 ·change 0<=(-1)*zP+((-2)*zR+(2*zoPhi2+(zd+(2*zg))))\/0<=2*zoPhi2+(2*zg+((-2)*zg1+(zl+(zo))))\/False
  clear*-h66
  first | omega | grind only
 ·change 0<=(-1)*zP+((-2)*zR+(zd+(2*zg1+((-1)*zl+((-1)*zo)))))\/0<=(-2)*zoPhi2+((-2)*zg+(2*zg1+((-1)*zl+((-1)*zo))))\/False
  clear*-h66
  first | omega | grind only
 ·change 0<=(-1)*zP+((-2)*zT+(2*zoPhi2+(zd+(2*zyy))))\/0<=2*zoPhi2+(zl+(zo+(2*zyy+((-2)*zzd))))\/False
  clear*-h65
  first | omega | grind only
 ·change 0<=(-1)*zR+(zoPhi2+((-1)*zzd))\/0<=(-1)*zT+(zoPhi2+((-1)*zg1))\/False
  clear*-h64
  first | omega | grind only
 ·change 0<=2*zP+((-2)*zd+((-1)*zF+((-4)*zyy)))\/0<=2*zP+((-2)*zd+((-1)*zy+((-4)*zzd)))\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-2)*zP+(2*zd+(zy+(4*zzd)))\/0<=(-1)*zF+(zy+((-4)*zyy+(4*zzd)))\/False
  clear*-h63
  first | omega | grind only
 ·change 0<=(-1)*zg+(zmm22)\/0<=(-1)*zg1+(zmm22)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zdv1+(2*zg+((-1)*zh+((-1)*zi+((-1)*zmm20+(zo)))))\/0<=(-1)*zmm20\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zm\/0<=2*zQ+(za+(ze+((-1)*zi+((-1)*zm+((-1)*zmm18+(2*zyy))))))\/False
  clear*-h57
  first | omega | grind only
 ·change 0<=(-1)*ze+(zmm18+((-1)*zo+((-2)*zyy)))\/0<=(-1)*zmm17+(zmm18)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)+(za+(zmm16+((-1)*zmm17)))\/0<=(-1)*zmm17\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zdv1+((-2)*ze+(zi+(zmm16)))\/0<=(-1)*zdv15+(zmm16)\/False
  clear * -
  first | omega | grind only
 ·change (-1)*zoPhi2<0\/0<=(-1)*zoPhi2+((-1)*zs)\/False
  clear*-h54
  first | omega | grind only
 ·change 0<=(-1)*zs\/0<=(-1)*zoPhi2\/False
  clear*-h54
  first | omega | grind only
 ·change 0<=ze+((-1)*zF+(4*zzd))\/0<=ze+((-4)*zg1+(4*zzd))\/False
  clear*-h51
  first | omega | grind only
 ·change 0<=ze+((-4)*zg+(4*zyy))\/0<=ze+((-1)*zy+(4*zyy))\/False
  clear*-h50
  first | omega | grind only
 ·change 0<=(-1)*zg1\/0<=(-1)*zzd\/False
  clear*-h49
  first | omega | grind only
 ·change 0<=(-1)*zY\/0<=(-1)*zX\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=zY\/0<=zY+((-1)*zX)\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=(-1)*zY+(zX)\/0<=zX\/False
  clear*-h45
  first | omega | grind only
 ·change 0<=(-1)*zg\/0<=(-1)*zyy\/False
  clear*-h40
  first | omega | grind only
 ·change 0<=(-1)*zg\/0<=2*zQ+(za+(ze+((-1)*zi+((-1)*zm))))\/False
  clear*-h38
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zdv1+((-1)*ze+(2*zg+(zi+((-1)*zmm11+(zo))))))\/0<=(-1)*zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(3*zi+((-1)*zmm7))\/0<=zmm6+((-1)*zmm7)\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-1)*zh+(2*zi+(2*zm+((-1)*zmm6))))\/0<=(-1)*ze+(4*zi+(4*zm+((-1)*zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zdv1+(2*zg+((-1)*zmm4+(zo))))\/0<=(-1)*zmm4\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zdv1+(zmm3)\/0<=(-2)*zg+(zm+(zmm3+((-1)*zo)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)+((-1)*zP+(2*zb+((-3)*zd+((-2)*zdv23+((-11)*zi+((-3)*zk+(5*zs+((-1)*zv+((-2)*zyy)))))))))\/False
  clear*-bad
  first | omega | grind only
 ·change 0<=2*zdv30+((-1)*zg1)\/False
  clear*-h76
  first | omega | grind only
 ·change 0<=(-2)*zdv30+(zg1)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(64*zdv29))\/False
  clear*-h74
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-64)*zdv29))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv28+(zv)\/False
  clear*-h73
  first | omega | grind only
 ·change 0<=1+(2*zdv28+((-1)*zg+(zyy)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv28+(zg+((-1)*zyy))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv27+((-1)*zg+(zv+(zX+(zyy+(zZz)))))\/False
  clear*-h72
  first | omega | grind only
 ·change 0<=1+((-1)*zY+(2*zdv27))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv26+((-1)*zg+(zv+(zX+(zyy+(zZz)))))\/False
  clear*-h71
  first | omega | grind only
 ·change 0<=1+(2*zdv26+((-1)*zX))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv26+(zX)\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zdv25+((-1)*zU+((-1)*zX))\/False
  clear*-h70
  first | omega | grind only
 ·change 0<=(-2)*zdv25+(zU+(zX))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*zR+(zT+(2*zdv24))\/False
  clear*-h69
  first | omega | grind only
 ·change 0<=zR+((-1)*zT+((-2)*zdv24))\/False
  clear * -
  first | omega | grind only
 ·change 0<=3*zP+((-6)*zb+(11*zd+(2*zdv23+(28*zi+(6*zk+((-4)*zl+((-4)*zo+((-2)*zs))))))))\/False
  clear*-h68
  first | omega | grind only
 ·change 0<=1+((-1)*za+(2*zdv23))\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+((-2)*zdv23)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zP+((-1)*zd+((-2)*zmm22))\/False
  clear*-h62
  first | omega | grind only
 ·change 0<=zg1+((-1)*zmm22)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zP+(zR+(zdv21+((-1)*zg+(zi))))\/False
  clear*-h61
  first | omega | grind only
 ·change 0<=1+((-2)*zdv21+(zmm20))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm20\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv1+((-2)*zg+(zh+(zi+(zmm20+((-1)*zo)))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zP+(zd)\/False
  clear*-h59
  first | omega | grind only
 ·change 0<=zP+((-1)*zd)\/False
  clear*-h58
  first | omega | grind only
 ·change 0<=ze+((-1)*zmm18+(zo+(2*zyy)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm17+((-1)*zmm18)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm17\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-1)*za+((-1)*zmm16+(zmm17)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv1+(2*ze+((-1)*zi+((-1)*zmm16)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zdv15+((-1)*zmm16)\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(2*zdv15+((-3)*ze+(3*zi)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(za+((-2)*zdv15+(3*ze+((-3)*zi))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+(zo+(2*zyy))\/False
  clear*-h56
  first | omega | grind only
 ·change 0<=zd+(zi+(2*zzd))\/False
  clear*-h55
  first | omega | grind only
 ·change 0<=1+(2*zdv14+((-1)*zo))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-2)*zdv14+(zo)\/False
  clear * -
  first | omega | grind only
 ·change 0<=3+(4*zdv13+((-1)*zh))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-4)*zdv13+(zh)\/False
  clear * -
  first | omega | grind only
 ·change 0<=zR+(za+((-1)*zg+((-1)*zo+((-1)*zyy+(zZz)))))\/False
  clear*-h44
  first | omega | grind only
 ·change 0<=(-1)*zR+((-1)*za+(zg+(zo+(zyy+((-1)*zZz)))))\/False
  clear*-h44
  first | omega | grind only
 ·change 0<=2*zR+((-1)*zT+(za+((-2)*zg+((-1)*zo+(zU)))))\/False
  clear*-h43
  first | omega | grind only
 ·change 0<=(-2)*zR+(zT+((-1)*za+(2*zg+(zo+((-1)*zU)))))\/False
  clear*-h43
  first | omega | grind only
 ·change 0<=4*zR+(2*zY+(2*za+((-2)*zg+(zl+((-1)*zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zR+((-2)*zY+((-2)*za+(2*zg+((-1)*zl+(zo)))))\/False
  clear*-h42
  first | omega | grind only
 ·change 0<=(-4)*zH+(4*zR+(2*za+((-1)*zk+(2*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=4*zH+((-4)*zR+((-2)*za+(zk+((-2)*zX))))\/False
  clear*-h41
  first | omega | grind only
 ·change 0<=zyy\/False
  clear*-h39
  first | omega | grind only
 ·change 0<=zQ+(zR+(za+(zdv12+((-1)*zg+((-1)*zo)))))\/False
  clear*-h37
  first | omega | grind only
 ·change 0<=1+((-2)*zdv12+(zmm11))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm11\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zdv1+(ze+((-2)*zg+((-1)*zi+(zmm11+((-1)*zo))))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+(4*zR+((-1)*ze+(zmm7)))\/False
  clear*-h35
  first | omega | grind only
 ·change 0<=zT+(3*zi+(zk))\/False
  clear*-h34
  first | omega | grind only
 ·change 0<=zg1\/False
  clear*-h29
  first | omega | grind only
 ·change 0<=zg\/False
  clear*-h28
  first | omega | grind only
 ·change 0<=1+(4*zT+(zmm7))\/False
  clear*-h26
  first | omega | grind only
 ·change 0<=(-1)*za+((-3)*zi+(zmm7))\/False
  clear * -
  first | omega | grind only
 ·change 0<=(-1)*za+(zh+((-2)*zi+((-2)*zm+(zmm6))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=ze+((-4)*zi+((-4)*zm+(zmm6)))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zQ+(zR+(za+(zdv5+((-1)*zg+((-1)*zo)))))\/False
  clear*-h25
  first | omega | grind only
 ·change 0<=1+((-2)*zdv5+(zmm4))\/False
  clear * -
  first | omega | grind only
 ·change 0<=zmm4\/False
  clear * -
  first | omega | grind only
 ·change 0<=za+(zdv1+((-2)*zg+(zmm4+((-1)*zo))))\/False
  clear * -
  first | omega | grind only
 ·change 0<=2*zR+(za+(zi+((-1)*zmm3)))\/False
  clear*-h24
  first | omega | grind only
 ·change 0<=zQ+((-1)*zd+((-2)*zg1))\/False
  clear*-h22
  first | omega | grind only
 ·change 0<=(-1)*zQ+(zd+(2*zg1))\/False
  clear*-h22
  first | omega | grind only
 ·change 0<=(-2)*zd+((-1)*zF+(zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=2*zd+(zF+((-1)*zo))\/False
  clear*-h21
  first | omega | grind only
 ·change 0<=zzd\/False
  clear*-h20
  first | omega | grind only
 ·change 0<=1+((-1)*zF)\/False
  clear*-h19
  first | omega | grind only
 ·change 0<=zF\/False
  clear*-h18
  first | omega | grind only
 ·change 0<=1+((-1)*zy)\/False
  clear*-h17
  first | omega | grind only
 ·change 0<=zy\/False
  clear*-h16
  first | omega | grind only
 ·change 0<=(-2)*zdv1+(2*zi+(zk))\/False
  clear*-h14
  first | omega | grind only
 ·change 0<=2*zdv1+((-1)*zm)\/False
  clear * -
  first | omega | grind only
 ·change 0<=1+((-2)*zdv1+(zm))\/False
  clear * -
  first | omega | grind only
 ·change 0<=4*zg+((-1)*zm+(2*zo))\/False
  clear*-h13
  first | omega | grind only
 ·change 0<=zm\/False
  clear*-h12
  first | omega | grind only
 ·change 0<=za+(zh+((-2)*zo+((-1)*zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=(-1)*za+((-1)*zh+(2*zo+(zy)))\/False
  clear*-h10
  first | omega | grind only
 ·change 0<=zh+(zi)\/False
  clear*-h9
  first | omega | grind only
 ·change 0<=za\/False
  clear*-h8
  first | omega | grind only
 ·change 0<=(-1)*zH+(ze+((-1)*zi))\/False
  clear*-h7
  first | omega | grind only
 ·change 0<=zH\/False
  clear*-h6
  first | omega | grind only
 ·change 0<=(-1)*zb+(zi)\/False
  clear*-h5
  first | omega | grind only
 ·change 0<=ze+((-1)*zi)\/False
  clear*-h3
  first | omega | grind only
 ·change 0<=zi\/False
  clear*-h2
  first | omega | grind only
 ·change 0<=1+((-1)*ze)\/False
  clear*-h1
  first | omega | grind only
 ·change 0<=ze\/False
  clear*-h0
  first | omega | grind only
end Bill80xuDgPPa0
end ProximityPrize.SubmissionBinaryLower.ubP.Trace75
