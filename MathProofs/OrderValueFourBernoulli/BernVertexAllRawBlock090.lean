import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111111 : BernAllVtxCert := .sym
theorem AllVertexPart_r111111 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111111 _ (by decide +kernel)
#print axioms AllVertexPart_r111111
end FourBernoulliIntervals
