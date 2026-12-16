import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,35/64,285/512⟩ := coverOfChecked ⟨decode "BDXBbbbbDca", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,285/512,145/256⟩ := coverOfChecked ⟨decode "BDXbaaDba", by decide +kernel⟩
theorem frontier149 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,35/64,145/256⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
end PPT.Five
