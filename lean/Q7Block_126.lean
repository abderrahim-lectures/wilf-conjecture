import Q7Checker

namespace GeneralProfilesD7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def q7Block_126 : ProfileBlock :=
  { n := 7, p := [1,0,0,0,6], raw := [(2, 10, 0, 21), (3, 15, 0, 56), (4, 20, 0, 126), (5, 25, 0, 252), (6, 30, 0, 462), (7, 35, 0, 792)], recs := [
    { cell := 0, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 959, lowD := 1 },
    { cell := 1, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 5761, lowD := 6 },
    { cell := 2, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4802, lowD := 5 },
    { cell := 3, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 3843, lowD := 4 },
    { cell := 4, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2884, lowD := 3 },
    { cell := 5, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4809, lowD := 5 },
    { cell := 6, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 1925, lowD := 2 },
    { cell := 7, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4816, lowD := 5 },
    { cell := 8, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2891, lowD := 3 },
    { cell := 9, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 3857, lowD := 4 },
    { cell := 10, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4823, lowD := 5 },
    { cell := 11, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 5789, lowD := 6 },
    { cell := 12, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 959, lowD := 1 },
    { cell := 13, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 5761, lowD := 6 },
    { cell := 14, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4802, lowD := 5 },
    { cell := 15, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 3843, lowD := 4 },
    { cell := 16, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2884, lowD := 3 },
    { cell := 17, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4809, lowD := 5 },
    { cell := 18, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 1925, lowD := 2 },
    { cell := 19, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4816, lowD := 5 },
    { cell := 20, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2891, lowD := 3 },
    { cell := 21, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 3857, lowD := 4 },
    { cell := 22, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4823, lowD := 5 },
    { cell := 23, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 5789, lowD := 6 }
  ] }

theorem q7Block_126_ok : checkBlock q7Block_126 = true := rfl

end GeneralProfilesD7
