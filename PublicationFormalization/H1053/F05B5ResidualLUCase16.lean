module

public import PublicationFormalization.H1053.F05B5ResidualLUBridge
public import PublicationFormalization.H1053.F05B5ResidualPivotTable

namespace PublicationFormalization.H1053.ResidualLU16

-- Untrusted generated LU input for exact table row 16 (one-based).
-- Matrix SHA-256 ac3238eb454ada8942c3090029a67b22e300770089298440ab14cff2c7be8c19; minor SHA-256 1a6e2a99645624ba50772993e34bbb70912d118264adcabe2f935ceeaad1e37d.
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private def r : F05B5ResidualPivot := f05B5ResidualPivotTable[15]'(by decide +kernel)
private def wordsWords : Array Nat := #[
  0x5100004e18020004882100009, 0x18400038a940100080a00000b, 0x400c002129402800b02100004, 0x80a003c5040a000422000003,
  0x14000088a2040000c02000510, 0x8100001100660002482000120, 0x2500003264120004800000442, 0xc000300888100240810018a,
  0x2600090aa011000c02000058, 0x208600f90821880242010020a, 0xe0010f6a6040040e88024400, 0xc081026105244100b80500900,
  0xc02108d2601440244a0101401, 0x4080c0e132a8040ed09402101, 0x402044b0d0910410a29101150, 0x6010217510190287d21008101,
  0x808010d104800044508030400, 0x80201070440000448a0120010, 0xa0000a6204010122820060400, 0x200084908230001c500485050,
  0xc149009a1c02400428b002820, 0x4004000a04026000583200008, 0xe003001618020000620008824, 0x4205d8a201c8050bb0000c,
  0x60124088d010920422210a288, 0x20cd40108a00422a0000c, 0x4029200201144544524020, 0xa00218c8861000200aa0d1080,
  0x2000024b00208020552801020, 0x8100c0200011514101280, 0xa203842005405c8024800, 0x40100c16421000602a0072000,
  0xc0000156402003202e0321800, 0x40000181c010001953c40f000, 0x800001818000001450c150000, 0x8e0040c8ad4614046020040a1,
  0x989208910060884e00c2000b, 0x6d3800087d40c200c82001208, 0x40c840a830e83804a03804107, 0x2a6800c01b11a40020800030e,
  0x509e002c1821a084b03001006, 0x83c090482e0a000a98a020530, 0x176004680e8700544a0000068, 0x91a6092a043a0101ca0020060,
  0x30c604c08a38980cd2a8053c0, 0x40015007902c4148bc4004c10, 0xa80150c4f69140344290e4c00, 0xec112a6764284021190401d40,
  0xa10e440d2210693a3860a050, 0x26809ec1c4300164ce0450100, 0x4000e282142209c428b2228a0, 0xc0195cc40a10d624008028020,
  0xe118230e082008a43a0008228, 0x4048a180c010809522bc09280, 0xa14487018010010d0ba0e1008, 0xc00170408220002d2e10d4000,
  0xa4d8205010c6d0410c010c81, 0x1d024c2e40c3f46422a0804a4, 0xd2b2188004a4b84330840a02, 0x1ad4418d00013e8b20088a041,
  0x16e2980b4003897c18a850442, 0xc9057a7808843c9344280011, 0x11d768900001a29040048884, 0xd948407c0a463440c091104bf,
  0xd90d204008640982541900d26, 0x151a00080916c220222160369, 0x5844404829c8080a40780219a, 0x2a42007c00c194108010842c7,
  0x389e002439492881413c0834a, 0x96c490390804080a802c34188, 0x3462043268c0805040a121672, 0x352609022c4e0103100161302,
  0x22e004598281100a402d85108, 0xe80f20716ac018a2c5632510, 0xca305c52d31502706081ddc41, 0xcb12b11353541011d0468441,
  0x4220c5354299040b23d285150, 0x82a0957242b80043df01a1110, 0x414d604504025940745a340a8, 0xe05b10565002a4604a00cea24,
  0xc11f02021c02e1a0411661224, 0x4052e04982109e19511a85288, 0xa0461f0942201868476825088, 0x10fd16020005f16512f3000,
  0x881722390263808d88e06c37, 0x7d78082a7d10b010e2301da98, 0x6c1408404946e803ce1c09c61, 0xa9c056558a19400a2d20a2d7,
  0x7a40d0a0cb89840dd24f467a, 0xa081a24536a006f9b15458c41, 0x157343482014e03ae0daa24, 0x3c6652a804a7b8133ca82804,
  0x1dc5f200272a2882004524125, 0xbb3b0c002d17d2000011835cc, 0xc89b091000144800010b21120, 0x483e651030f8ac82001005384,
  0x87e41f000c4b8141004d2036a, 0xe0a16f1011244329005658901, 0x2017e910043223c105142d00c, 0xf36f53002e0d6933011ed5c57]
private def words : Vector (BitVec 100) 100 :=
  Vector.ofFn fun i => BitVec.ofNat 100 (wordsWords[i.val]!)

private def lowerWords : Array Nat := #[
  0x1, 0x3, 0x4, 0xb,
  0x10, 0x20, 0x42, 0x8a,
  0x158, 0x20a, 0x400, 0x900,
  0x1409, 0x2109, 0x5050, 0x8109,
  0x14400, 0x24510, 0x64400, 0xa1150,
  0x102920, 0x200008, 0x408924, 0xa0000c,
  0x140a388, 0x3b0000c, 0x4404120, 0xb5f5180,
  0x13905120, 0x37005380, 0x42404800, 0x8b452000,
  0x1e2725800, 0x23502b000, 0x4e6170000, 0xe821240a9,
  0x1fa0c20003, 0x34a9005208, 0x4aa382410f, 0xe50010030e,
  0x191aa005006, 0x251ab120130, 0x6e8ab004568, 0xde008024560,
  0x18500a9256c0, 0x39f725524910, 0x74e1200c0c00, 0xf4a6fb005940,
  0x1fd10d120a150, 0x38b2cc9570100, 0x75025822228a0, 0xaf110a0128120,
  0x14843cab108328, 0x35967ea0d0d380, 0x79c802504e5008, 0xd2f9bceb4d4000,
  0x1343bdc6e434d89, 0x275390a895844a4, 0x4821fb2f1d40a02, 0xb02c371aa88e449,
  0x1d926ca8a8870042, 0x213f8db80e684519, 0x7ba8a73e68448984, 0x986b79c6291301b7,
  0x19220f9026bd04c26, 0x30c76af2080164661, 0x4f38ccf044ec0659a, 0x9fc9ce487805a07cf,
  0x1eeec1717cf2d0c74a, 0x3d2d8a7b16a8c34088, 0x6457cb0f9d81121672, 0xf336ae047d08165302,
  0x1d03a59b82daa8a1108, 0x3e6cb0fa07586212010, 0x7fd496ff15d091d9849, 0xb2673037beb9b468049,
  0x1d0b73e44ff8bf7a1050, 0x3eceff7a46dd115a1410, 0x499830a159e625a340a8, 0xd9e9ea4d7e29284eeb24,
  0x18e0cd2c5e01ffb665324, 0x3dd4ba40b49b3fbfa1388, 0x405aedbfeaeecfc901188, 0xab4044fa1fff23a2d7000,
  0x1edb018091210881f2683f, 0x3f773ce01ee9710b41de98, 0x5c841b817bbc64e990d969, 0x8ef8e4f30a26354f60a2df,
  0x197db3be9c92dd5990f067a, 0x3c2f83bfd8e7ac4bc078849, 0x450abb81336401a6e4fab24, 0xa1b141b0f9c52fb96f82804,
  0x152ab0a9383aaf7b4650402d, 0x37288426d366240aa21870cc, 0x73fe01acb7321290f1b25020, 0xdb53bda3939b007588121284,
  0x115aa75d8ff00fc3e4fd2466a, 0x26a9bf8e1b6e342716f278909, 0x6605f904a18fbd8919350900c, 0xd265a8c937352e2f1d0fd5d5f]
private def lower : Vector (BitVec 100) 100 :=
  Vector.ofFn fun i => BitVec.ofNat 100 (lowerWords[i.val]!)

private def upperWords : Array Nat := #[
  0x5100004e18020004882100009, 0x49400076b1421004088100002, 0x400c002129402800b02100004, 0x104a0004f900b000c28000008,
  0x14000088a2040000c02000510, 0x8100001100660002482000120, 0x6c400044d5501000888100440, 0x59ca004240cab0068a8000180,
  0x6a6a00582455b0004a0100100, 0x798c008b40632806880000200, 0xe0010f6a6040040e88024400, 0xaaeb02392171f100f20400800,
  0x8f6b186e2712f060e82025000, 0x6ba0c0f3f7ff040ad03402000, 0xb70b5c1280d7e470021024000, 0x4b302167d54e0283d2b008000,
  0x398b5c352253e474ba1030000, 0x47415c44e4825474eab020000, 0x5e4a1ac2c650b166822040000, 0xfa00c02e12a10408503480000,
  0xeb68c219eebf050c08a100000, 0x504e000efd02d0009ab200000, 0xaabe2320e14e6b81f0b400000, 0xc2076a7625480b8a800000,
  0xb05a82a9ce13670c5a1000000, 0x5b364020ea9cf480402000000, 0xf6db7de9458a2eb7a4c000000, 0xdbf8a5837c14ec59408000000,
  0xf3026698ee84e632170000000, 0x9cf91c15cc9867085a0000000, 0xec689f282e548f311c0000000, 0xd65bce38e839452c680000000,
  0xf9aef745308c555cd00000000, 0x81c021f288b46a05e00000000, 0x40cfa9e7cbdd735c400000000, 0x40c08493c7ce09f9800000000,
  0xcef9564d8b621429000000000, 0x93a84e56b5ff8012000000000, 0xf22cd508e1de36d4000000000, 0x130507a55fea21c8000000000,
  0x8f8cd52471cbd6d0000000000, 0x6fcecff3840acb20000000000, 0x1eb22a391402fc40000000000, 0xd081dfe2251e4080000000000,
  0x8a1f57e82a757b00000000000, 0xaeafb81c9645d200000000000, 0x85742a81faf8f400000000000, 0xe3380e0354c52800000000000,
  0xdc350dab61d13000000000000, 0xe044b696c7582000000000000, 0xda3024e9a18f4000000000000, 0x6505cf13fa0d8000000000000,
  0xc33e402d017d0000000000000, 0x819ec3b36e2a0000000000000, 0x132c04f538240000000000000, 0xb5d7a29092c80000000000000,
  0x1a8bd08c0e100000000000000, 0xd7d426c778200000000000000, 0x5367c35bc6400000000000000, 0x63e37ffb32800000000000000,
  0x1b13477305000000000000000, 0x8b22d69732000000000000000, 0xcccf6eb8ec000000000000000, 0x2884a75ac8000000000000000,
  0xba92aebc90000000000000000, 0x5c45169660000000000000000, 0x7fbf4dc5c0000000000000000, 0xaaa12e2680000000000000000,
  0x59bb6c2f00000000000000000, 0x1410a62200000000000000000, 0x61459fe400000000000000000, 0x8396f42800000000000000000,
  0x2bc674d000000000000000000, 0xf944ae000000000000000000, 0xdc72474000000000000000000, 0xa9b31f8000000000000000000,
  0x4f05770000000000000000000, 0x89c9020000000000000000000, 0xa36abc0000000000000000000, 0x812380000000000000000000,
  0xfc62300000000000000000000, 0x720b200000000000000000000, 0x20b400000000000000000000, 0xe62f800000000000000000000,
  0x3589000000000000000000000, 0x4582000000000000000000000, 0x57c4000000000000000000000, 0x3608000000000000000000000,
  0xd3d0000000000000000000000, 0xd620000000000000000000000, 0xc0000000000000000000000, 0x3c80000000000000000000000,
  0xa100000000000000000000000, 0x8200000000000000000000000, 0x1c00000000000000000000000, 0x4800000000000000000000000,
  0x1000000000000000000000000, 0xe000000000000000000000000, 0x4000000000000000000000000, 0x8000000000000000000000000]
private def upper : Vector (BitVec 100) 100 :=
  Vector.ofFn fun i => BitVec.ofNat 100 (upperWords[i.val]!)

private def blocks : List (List (Fin 100)) := [[0, 1, 2, 3, 4, 5, 6, 7],
  [8, 9, 10, 11, 12, 13, 14, 15],
  [16, 17, 18, 19, 20, 21, 22, 23],
  [24, 25, 26, 27, 28, 29, 30, 31],
  [32, 33, 34, 35, 36, 37, 38, 39],
  [40, 41, 42, 43, 44, 45, 46, 47],
  [48, 49, 50, 51, 52, 53, 54, 55],
  [56, 57, 58, 59, 60, 61, 62, 63],
  [64, 65, 66, 67, 68, 69, 70, 71],
  [72, 73, 74, 75, 76, 77, 78, 79],
  [80, 81, 82, 83, 84, 85, 86, 87],
  [88, 89, 90, 91, 92, 93, 94, 95],
  [96, 97, 98, 99]]

private theorem projection0 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 100)) = true := by decide +kernel
private theorem projection1 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 100)) = true := by decide +kernel
private theorem projection2 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 100)) = true := by decide +kernel
private theorem projection3 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([24, 25, 26, 27, 28, 29, 30, 31] : List (Fin 100)) = true := by decide +kernel
private theorem projection4 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([32, 33, 34, 35, 36, 37, 38, 39] : List (Fin 100)) = true := by decide +kernel
private theorem projection5 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([40, 41, 42, 43, 44, 45, 46, 47] : List (Fin 100)) = true := by decide +kernel
private theorem projection6 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([48, 49, 50, 51, 52, 53, 54, 55] : List (Fin 100)) = true := by decide +kernel
private theorem projection7 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([56, 57, 58, 59, 60, 61, 62, 63] : List (Fin 100)) = true := by decide +kernel
private theorem projection8 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([64, 65, 66, 67, 68, 69, 70, 71] : List (Fin 100)) = true := by decide +kernel
private theorem projection9 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([72, 73, 74, 75, 76, 77, 78, 79] : List (Fin 100)) = true := by decide +kernel
private theorem projection10 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([80, 81, 82, 83, 84, 85, 86, 87] : List (Fin 100)) = true := by decide +kernel
private theorem projection11 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([88, 89, 90, 91, 92, 93, 94, 95] : List (Fin 100)) = true := by decide +kernel
private theorem projection12 : f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words ([96, 97, 98, 99] : List (Fin 100)) = true := by decide +kernel
private theorem projectionAll : blocks.all (f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList words) = true := by
  simp only [blocks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨projection0, projection1, projection2, projection3, projection4, projection5, projection6, projection7, projection8, projection9, projection10, projection11, projection12⟩

private theorem factor0 : checkBinaryLUByIterator words lower upper ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 100)) = true := by decide +kernel
private theorem factor1 : checkBinaryLUByIterator words lower upper ([8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 100)) = true := by decide +kernel
private theorem factor2 : checkBinaryLUByIterator words lower upper ([16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 100)) = true := by decide +kernel
private theorem factor3 : checkBinaryLUByIterator words lower upper ([24, 25, 26, 27, 28, 29, 30, 31] : List (Fin 100)) = true := by decide +kernel
private theorem factor4 : checkBinaryLUByIterator words lower upper ([32, 33, 34, 35, 36, 37, 38, 39] : List (Fin 100)) = true := by decide +kernel
private theorem factor5 : checkBinaryLUByIterator words lower upper ([40, 41, 42, 43, 44, 45, 46, 47] : List (Fin 100)) = true := by decide +kernel
private theorem factor6 : checkBinaryLUByIterator words lower upper ([48, 49, 50, 51, 52, 53, 54, 55] : List (Fin 100)) = true := by decide +kernel
private theorem factor7 : checkBinaryLUByIterator words lower upper ([56, 57, 58, 59, 60, 61, 62, 63] : List (Fin 100)) = true := by decide +kernel
private theorem factor8 : checkBinaryLUByIterator words lower upper ([64, 65, 66, 67, 68, 69, 70, 71] : List (Fin 100)) = true := by decide +kernel
private theorem factor9 : checkBinaryLUByIterator words lower upper ([72, 73, 74, 75, 76, 77, 78, 79] : List (Fin 100)) = true := by decide +kernel
private theorem factor10 : checkBinaryLUByIterator words lower upper ([80, 81, 82, 83, 84, 85, 86, 87] : List (Fin 100)) = true := by decide +kernel
private theorem factor11 : checkBinaryLUByIterator words lower upper ([88, 89, 90, 91, 92, 93, 94, 95] : List (Fin 100)) = true := by decide +kernel
private theorem factor12 : checkBinaryLUByIterator words lower upper ([96, 97, 98, 99] : List (Fin 100)) = true := by decide +kernel
private theorem factorAll : blocks.all (checkBinaryLUByIterator words lower upper) = true := by
  simp only [blocks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12⟩

/-- Exact checked characteristic-zero rank at the recorded row. -/
public theorem rank {K : Type*} [Field K] [CharZero K] :
    let item := f05B5ResidualPivotTable[15]'(by decide +kernel)
    ((f06ArchiveIntegralMatrix item.caps item.counts 3 item.seed).map (Int.castRingHom K)).rank =
      f06PowerCount item.caps 3 :=
  r.rank_of_packed_lu (by decide +kernel) words lower upper blocks (by decide +kernel) projectionAll factorAll

end PublicationFormalization.H1053.ResidualLU16
