import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r010010111 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 1459093503) (.vertex 1610612735)) (.splitZ (.vertex 1995964415) (.splitE (.vertex 1610612735) (.splitP (.vertex 2147483647) (.vertex 3758096383))))) (.vertex 1576795135))
theorem AllVertexPart_r010010111 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r010010111 _ (by decide +kernel)
#print axioms AllVertexPart_r010010111
private def cert_AllVertexPart_r0100110 : BernAllVtxCert := (.splitZ (.vertex 1425275903) (.vertex 1560017919))
theorem AllVertexPart_r0100110 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0100110 _ (by decide +kernel)
#print axioms AllVertexPart_r0100110
private def cert_AllVertexPart_r0100111 : BernAllVtxCert := (.splitZ (.vertex 1425275903) (.splitE (.splitP (.splitQ (.vertex 1560017919) (.splitZ (.vertex 1560017919) .sym)) .sym) (.splitP (.vertex 1576795135) .sym)))
theorem AllVertexPart_r0100111 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0100111 _ (by decide +kernel)
#print axioms AllVertexPart_r0100111
end FourBernoulliIntervals
