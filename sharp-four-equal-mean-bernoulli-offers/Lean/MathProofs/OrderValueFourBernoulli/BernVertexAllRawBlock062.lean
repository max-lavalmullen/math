import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1010110 : BernAllVtxCert := (.splitZ (.splitE (.splitP .sym (.splitQ .sym .sym)) .sym) (.splitE (.splitP .sym (.splitQ .sym .sym)) .sym))
theorem AllVertexPart_r1010110 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1010110 _ (by decide +kernel)
#print axioms AllVertexPart_r1010110
private def cert_AllVertexPart_r1010111 : BernAllVtxCert := .sym
theorem AllVertexPart_r1010111 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1010111 _ (by decide +kernel)
#print axioms AllVertexPart_r1010111
private def cert_AllVertexPart_r101100 : BernAllVtxCert := .sym
theorem AllVertexPart_r101100 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r101100 _ (by decide +kernel)
#print axioms AllVertexPart_r101100
private def cert_AllVertexPart_r10110100 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.splitZ (.splitE (.vertex 3221225471) (.vertex 4026531839)) (.vertex 2952790015)) .sym)) (.vertex 2948464127))
theorem AllVertexPart_r10110100 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10110100 _ (by decide +kernel)
#print axioms AllVertexPart_r10110100
end FourBernoulliIntervals
