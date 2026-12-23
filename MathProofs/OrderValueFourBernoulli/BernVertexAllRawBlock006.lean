import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0001011001 : BernAllVtxCert := (.splitQ (.splitZ (.splitE (.splitP (.vertex 2147483647) (.vertex 3758096383)) (.vertex 4294967295)) (.vertex 3758096383)) (.splitZ (.vertex 4294967295) (.splitE (.splitP (.vertex 3221225471) .sym) (.vertex 4294967295))))
theorem AllVertexPart_r0001011001 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨105553116266496,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0001011001 _ (by decide +kernel)
#print axioms AllVertexPart_r0001011001
private def cert_AllVertexPart_r000101101 : BernAllVtxCert := (.vertex 4294967295)
theorem AllVertexPart_r000101101 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000101101 _ (by decide +kernel)
#print axioms AllVertexPart_r000101101
private def cert_AllVertexPart_r00010111 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 4294967295) (.vertex 3221225471)) .sym) (.splitP (.vertex 4294967295) .sym))
theorem AllVertexPart_r00010111 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00010111 _ (by decide +kernel)
#print axioms AllVertexPart_r00010111
end FourBernoulliIntervals
