import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r10000111 : BernAllVtxCert := (.splitE (.splitP (.splitQ .sym (.splitZ (.vertex 1727528959) (.vertex 1879048191))) (.splitQ .sym (.splitZ (.vertex 1995964415) (.splitE (.vertex 2147483647) .sym)))) .sym)
theorem AllVertexPart_r10000111 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10000111 _ (by decide +kernel)
#print axioms AllVertexPart_r10000111
private def cert_AllVertexPart_r10001 : BernAllVtxCert := .sym
theorem AllVertexPart_r10001 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10001 _ (by decide +kernel)
#print axioms AllVertexPart_r10001
private def cert_AllVertexPart_r100100 : BernAllVtxCert := (.splitQ .sym (.splitZ (.splitE (.vertex 4026531839) .sym) (.splitE (.vertex 4026400767) .sym)))
theorem AllVertexPart_r100100 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r100100 _ (by decide +kernel)
#print axioms AllVertexPart_r100100
end FourBernoulliIntervals
